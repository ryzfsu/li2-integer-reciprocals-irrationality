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
def q11EdgeS002G021082F00U : Rat := ((14542642874291477816421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082F00LogArgument : Rat := ((212286236169865927261115330985373554177249241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082F00AtanArgument : Rat := ((14542642874291477816421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082F00U_exact : q11EdgeS002G021082X + frequencyEdge 0 = q11EdgeS002G021082F00U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 2 + (1 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (14542642874291477816421 : Int) * 5030425598317546645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G021082X + frequencyEdge 0) = N3.frac (14542642874291477816421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082F00U = N3.frac (14542642874291477816421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14542642874291477816421 : Int) * 5030425598317546645000 = (14542642874291477816421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X + frequencyEdge 0) = q11EdgeS002G021082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082F00LogArgument_exact : q11EdgeS002G021082F00U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082F00LogArgument := by
  have hBridge1 : q11EdgeS002G021082F00U = N3.frac (14542642874291477816421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14542642874291477816421 : Int) * (14542642874291477816421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (211488461769180695455892830985373554177249241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082F00U * q11EdgeS002G021082F00U) = N3.frac (211488461769180695455892830985373554177249241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00U ^ 2) = (q11EdgeS002G021082F00U * q11EdgeS002G021082F00U) := pow_two q11EdgeS002G021082F00U
  have hBridge8 : (q11EdgeS002G021082F00U ^ 2) = N3.frac (211488461769180695455892830985373554177249241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211488461769180695455892830985373554177249241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082F00U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082F00LogArgument = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 = (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082F00U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082F00AtanArgument_exact : q11EdgeS002G021082F00U / q11EdgeS002G021082Y = q11EdgeS002G021082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G021082F00U = N3.frac (14542642874291477816421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14542642874291477816421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (14542642874291477816421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082F00U / q11EdgeS002G021082Y) = N3.frac (14542642874291477816421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082F00AtanArgument = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14542642874291477816421 : Int) * 893182176650000000000 = (14542642874291477816421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082F00U / q11EdgeS002G021082Y) = q11EdgeS002G021082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082F00LogK : Int := 3
def q11EdgeS002G021082F00LogDown : Rat := ((1152981175213 : Rat) / 1099511627776)
def q11EdgeS002G021082F00LogUp : Rat := ((576490587607 : Rat) / 549755813888)
def q11EdgeS002G021082F00LogY : Rat := ((53469547437 : Rat) / 2252492802989)
theorem q11EdgeS002G021082F00LogK_exact : logRed q11EdgeS002G021082F00LogArgument = q11EdgeS002G021082F00LogK := by
  have hBridge1 : q11EdgeS002G021082F00LogArgument = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4700331476078635877609909172820820337664361 : Int) * 212286236169865927261115330985373554177249241 + (-39431278922579895068994282095106785691124708 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082F00LogArgument.num = (212286236169865927261115330985373554177249241 : Int) ∧ q11EdgeS002G021082F00LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (4700331476078635877609909172820820337664361) (-39431278922579895068994282095106785691124708) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212286236169865927261115330985373554177249241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212286236169865927261115330985373554177249241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212286236169865927261115330985373554177249241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202441453601667577177878986334006048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212286236169865927261115330985373554177249241 : Int) * 1 * (202441453601667577177878986334006048200000000 : Int) = (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082F00LogArgument / pow2z (3 : Int)) = N3.frac (212286236169865927261115330985373554177249241) (202441453601667577177878986334006048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202441453601667577177878986334006048200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202441453601667577177878986334006048199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212286236169865927261115330985373554177249241 : Int) * 3 ≤ (4 : Int) * 202441453601667577177878986334006048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172907105897072526928169952379903530268252277 rfl
  have hBridge42 : (q11EdgeS002G021082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202441453601667577177878986334006048200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202441453601667577177878986334006048199999999 rfl
  have hInt45 : (2 : Int) * 202441453601667577177878986334006048200000000 ≤ (212286236169865927261115330985373554177249241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231975801306262627427588020288108566131747723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G021082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212286236169865927261115330985373554177249241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G021082F00LogDown_exact : rdn (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK) = q11EdgeS002G021082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogArgument = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202441453601667577177878986334006048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212286236169865927261115330985373554177249241 : Int) * 1 * (202441453601667577177878986334006048200000000 : Int) = (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK) = N3.frac (212286236169865927261115330985373554177249241) (202441453601667577177878986334006048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202441453601667577177878986334006048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152981175213 : Int) * 202441453601667577177878986334006048200000000 ≤ (212286236169865927261115330985373554177249241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90958611439239350917626600963914131370518016 rfl
  have hInt18 : (212286236169865927261115330985373554177249241 : Int) * 1099511627776 < ((1152981175213 : Int)+1) * 202441453601667577177878986334006048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111482842162428226260252385370091916829481983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK)) = N3.frac (1152981175213) 1099511627776 := root129_rdn_cert (1152981175213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F00LogDown = N3.frac (1152981175213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152981175213 : Int) * 1099511627776 = (1152981175213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK)) = q11EdgeS002G021082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F00LogUp_exact : rup (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK) = q11EdgeS002G021082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G021082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogArgument = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202441453601667577177878986334006048200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212286236169865927261115330985373554177249241 : Int) * 1 * (202441453601667577177878986334006048200000000 : Int) = (212286236169865927261115330985373554177249241 : Int) * 25305181700208447147234873291750756025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK) = N3.frac (212286236169865927261115330985373554177249241) (202441453601667577177878986334006048200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202441453601667577177878986334006048200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152981175214 : Int)-1) * 202441453601667577177878986334006048200000000 < (212286236169865927261115330985373554177249241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90958611439239350917626600963914131370518015 rfl
  have hInt18 : (212286236169865927261115330985373554177249241 : Int) * 1099511627776 ≤ (1152981175214 : Int) * 202441453601667577177878986334006048200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111482842162428226260252385370091916829481984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK)) = N3.frac (1152981175214) 1099511627776 := root129_rup_cert (1152981175214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F00LogUp = N3.frac (576490587607) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152981175214 : Int) * 549755813888 = (576490587607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082F00LogArgument / pow2z q11EdgeS002G021082F00LogK)) = q11EdgeS002G021082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F00LogY_exact : logCoordinate q11EdgeS002G021082F00LogDown = q11EdgeS002G021082F00LogY := by
  have hBridge1 : q11EdgeS002G021082F00LogDown = N3.frac (1152981175213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1152981175213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53469547437 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082F00LogDown - (1 : Rat)) = N3.frac (53469547437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1152981175213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252492802989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082F00LogDown + (1 : Rat)) = N3.frac (2252492802989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53469547437 : Int) * 1099511627776 * (2252492802989 : Int) = (53469547437 : Int) * 1099511627776 * (2252492802989 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082F00LogDown - (1 : Rat)) / (q11EdgeS002G021082F00LogDown + (1 : Rat))) = N3.frac (53469547437) (2252492802989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082F00LogDown = ((q11EdgeS002G021082F00LogDown - (1 : Rat)) / (q11EdgeS002G021082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082F00LogDown = N3.frac (53469547437) (2252492802989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt23 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53469547437 : Int) * 2252492802989 = (53469547437 : Int) * 2252492802989 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082F00LogDown = q11EdgeS002G021082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082F00LogH0 : Rat := ((1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332 : Rat) / 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385)
def q11EdgeS002G021082F00LogH1 : Rat := ((255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489 : Rat) / 765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555)
def q11EdgeS002G021082F00LogH2 : Rat := ((10061113288251109671204003584044778163205528035116820821127896987037562655072 : Rat) / 50285318086426358617800268182022926055724015015817724110726090640845805620985)
def q11EdgeS002G021082F00LogH3 : Rat := ((283293570124578991175179604131840859031258496721575 : Rat) / 1982185857799548302227673272184783053963021114883357)
def q11EdgeS002G021082F00LogH4 : Rat := ((55836693035217719980096052 : Rat) / 502298658924206954766077979)
def q11EdgeS002G021082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F00LogP1 : Rat := ((2858992503117593268969 : Rat) / 5073723827517241967334121)
def q11EdgeS002G021082F00LogP2 : Rat := ((8173838132882601557785095255720815578322961 : Rat) / 25742673477916211717242510028373805895623650842641)
def q11EdgeS002G021082F00LogP3 : Rat := ((23368941943608063978912841149531760701776218514035160238821497209 : Rat) / 130611215808899632773507190083176431313568870170955127560327508158041053561)
def q11EdgeS002G021082F00LogP4 : Rat := ((66811629822565733961551811634730863880273086999928438460963004175253174723877219807521 : Rat) / 662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881)
def q11EdgeS002G021082F00LogP5 : Rat := ((191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849 : Rat) / 3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601)
def q11EdgeS002G021082F00LogP6 : Rat := ((546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681 : Rat) / 17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721)
theorem q11EdgeS002G021082F00LogH6_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 6 0 = q11EdgeS002G021082F00LogH6 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082F00LogH5_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 5 1 = q11EdgeS002G021082F00LogH5 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5073723827517241967334121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH6)) = q11EdgeS002G021082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 5 0 q11EdgeS002G021082F00LogH6 q11EdgeS002G021082F00LogH5 q11EdgeS002G021082F00LogH6_exact hBridge32
theorem q11EdgeS002G021082F00LogH4_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 4 2 = q11EdgeS002G021082F00LogH4 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH4 = N3.frac (55836693035217719980096052) (502298658924206954766077979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55810962102689661640675331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (1 : Int) * (55810962102689661640675331 : Int) = (2858992503117593268969 : Int) * 5073723827517241967334121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH5) = N3.frac (2858992503117593268969) (55810962102689661640675331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55810962102689661640675331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502298658924206954766077979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55810962102689661640675331 + (2858992503117593268969 : Int) * 9) * (502298658924206954766077979 : Int) = (55836693035217719980096052 : Int) * 9 * 55810962102689661640675331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH5)) = N3.frac (55836693035217719980096052) (502298658924206954766077979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502298658924206954766077979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502298658924206954766077979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55836693035217719980096052 : Int) * 502298658924206954766077979 = (55836693035217719980096052 : Int) * 502298658924206954766077979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH5)) = q11EdgeS002G021082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 4 1 q11EdgeS002G021082F00LogH5 q11EdgeS002G021082F00LogH4 q11EdgeS002G021082F00LogH5_exact hBridge32
theorem q11EdgeS002G021082F00LogH3_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 3 3 = q11EdgeS002G021082F00LogH3 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH3 = N3.frac (283293570124578991175179604131840859031258496721575) (1982185857799548302227673272184783053963021114883357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH4 = N3.frac (55836693035217719980096052) (502298658924206954766077979) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502298658924206954766077979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283169408257078328889667610312111864851860159269051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (55836693035217719980096052 : Int) * (283169408257078328889667610312111864851860159269051 : Int) = (17737409642951755073141974246999168485476778932 : Int) * 5073723827517241967334121 * 502298658924206954766077979 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH4) = N3.frac (17737409642951755073141974246999168485476778932) (283169408257078328889667610312111864851860159269051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283169408257078328889667610312111864851860159269051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1982185857799548302227673272184783053963021114883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283169408257078328889667610312111864851860159269051 + (17737409642951755073141974246999168485476778932 : Int) * 7) * (1982185857799548302227673272184783053963021114883357 : Int) = (283293570124578991175179604131840859031258496721575 : Int) * 7 * 283169408257078328889667610312111864851860159269051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH4)) = N3.frac (283293570124578991175179604131840859031258496721575) (1982185857799548302227673272184783053963021114883357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1982185857799548302227673272184783053963021114883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1982185857799548302227673272184783053963021114883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283293570124578991175179604131840859031258496721575 : Int) * 1982185857799548302227673272184783053963021114883357 = (283293570124578991175179604131840859031258496721575 : Int) * 1982185857799548302227673272184783053963021114883357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH4)) = q11EdgeS002G021082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 3 2 q11EdgeS002G021082F00LogH4 q11EdgeS002G021082F00LogH3 q11EdgeS002G021082F00LogH4_exact hBridge32
theorem q11EdgeS002G021082F00LogH2_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 2 4 = q11EdgeS002G021082F00LogH2 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH2 = N3.frac (10061113288251109671204003584044778163205528035116820821127896987037562655072) (50285318086426358617800268182022926055724015015817724110726090640845805620985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH3 = N3.frac (283293570124578991175179604131840859031258496721575) (1982185857799548302227673272184783053963021114883357) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1982185857799548302227673272184783053963021114883357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10057063617285271723560053636404585211144803003163544822145218128169161124197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (283293570124578991175179604131840859031258496721575 : Int) * (10057063617285271723560053636404585211144803003163544822145218128169161124197 : Int) = (809934193167589528789989528038590412145006390655199796535771773680306175 : Int) * 5073723827517241967334121 * 1982185857799548302227673272184783053963021114883357 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH3) = N3.frac (809934193167589528789989528038590412145006390655199796535771773680306175) (10057063617285271723560053636404585211144803003163544822145218128169161124197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10057063617285271723560053636404585211144803003163544822145218128169161124197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50285318086426358617800268182022926055724015015817724110726090640845805620985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10057063617285271723560053636404585211144803003163544822145218128169161124197 + (809934193167589528789989528038590412145006390655199796535771773680306175 : Int) * 5) * (50285318086426358617800268182022926055724015015817724110726090640845805620985 : Int) = (10061113288251109671204003584044778163205528035116820821127896987037562655072 : Int) * 5 * 10057063617285271723560053636404585211144803003163544822145218128169161124197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH3)) = N3.frac (10061113288251109671204003584044778163205528035116820821127896987037562655072) (50285318086426358617800268182022926055724015015817724110726090640845805620985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50285318086426358617800268182022926055724015015817724110726090640845805620985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50285318086426358617800268182022926055724015015817724110726090640845805620985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10061113288251109671204003584044778163205528035116820821127896987037562655072 : Int) * 50285318086426358617800268182022926055724015015817724110726090640845805620985 = (10061113288251109671204003584044778163205528035116820821127896987037562655072 : Int) * 50285318086426358617800268182022926055724015015817724110726090640845805620985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH3)) = q11EdgeS002G021082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 2 3 q11EdgeS002G021082F00LogH3 q11EdgeS002G021082F00LogH2 q11EdgeS002G021082F00LogH3_exact hBridge32
theorem q11EdgeS002G021082F00LogH1_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 1 5 = q11EdgeS002G021082F00LogH1 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH1 = N3.frac (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489) (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH2 = N3.frac (10061113288251109671204003584044778163205528035116820821127896987037562655072) (50285318086426358617800268182022926055724015015817724110726090640845805620985) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50285318086426358617800268182022926055724015015817724110726090640845805620985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (10061113288251109671204003584044778163205528035116820821127896987037562655072 : Int) * (255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185 : Int) = (28764647464126719732435933997547760732430932696041076894260123878251752038589655737020071468060768 : Int) * 5073723827517241967334121 * 50285318086426358617800268182022926055724015015817724110726090640845805620985 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH2) = N3.frac (28764647464126719732435933997547760732430932696041076894260123878251752038589655737020071468060768) (255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185 + (28764647464126719732435933997547760732430932696041076894260123878251752038589655737020071468060768 : Int) * 3) * (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 : Int) = (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489 : Int) * 3 * 255133816549385137855025233498592966284521160439264091922087011708616386131093412883702979297384129185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH2)) = N3.frac (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489) (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489 : Int) * 765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 = (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489 : Int) * 765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH2)) = q11EdgeS002G021082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 1 4 q11EdgeS002G021082F00LogH2 q11EdgeS002G021082F00LogH1 q11EdgeS002G021082F00LogH2_exact hBridge32
theorem q11EdgeS002G021082F00LogH0_exact : hsum (q11EdgeS002G021082F00LogY ^ 2) 0 6 = q11EdgeS002G021082F00LogH0 := by
  have hBridge1 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt2 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge6 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge8 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F00LogH0 = N3.frac (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332) (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F00LogH1 = N3.frac (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489) (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555) := rfl
  have hInt19 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858992503117593268969 : Int) * (255220110491777518014222541300585609566718453237352215152769792080251141387209181850914039511788311489 : Int) * (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) = (243224127513611911415322395163578613775838536926778668438149147692051467722885083168914079919769843525629261108705443294947 : Int) * 5073723827517241967334121 * 765401449648155413565075700495778898853563481317792275766261035125849158393280238651108937892152387555 := rfl
  have hBridge23 : ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH1) = N3.frac (243224127513611911415322395163578613775838536926778668438149147692051467722885083168914079919769843525629261108705443294947) (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 + (243224127513611911415322395163578613775838536926778668438149147692051467722885083168914079919769843525629261108705443294947 : Int) * 1) * (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) = (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332 : Int) * 1 * 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH1)) = N3.frac (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332) (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332 : Int) * 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 = (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332 : Int) * 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F00LogY ^ 2) * q11EdgeS002G021082F00LogH1)) = q11EdgeS002G021082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 0 5 q11EdgeS002G021082F00LogH1 q11EdgeS002G021082F00LogH0 q11EdgeS002G021082F00LogH1_exact hBridge32
theorem q11EdgeS002G021082F00LogP0_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F00LogP0 := by
  have hBridge1 : q11EdgeS002G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082F00LogP1_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F00LogP1 := by
  have hBridge1 : q11EdgeS002G021082F00LogP1 = N3.frac (2858992503117593268969) (5073723827517241967334121) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2858992503117593268969 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 1 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP0 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2858992503117593268969 : Int) * 5073723827517241967334121 = (2858992503117593268969 : Int) * 5073723827517241967334121 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP0 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 0 q11EdgeS002G021082F00LogP0 q11EdgeS002G021082F00LogP1 q11EdgeS002G021082F00LogP0_exact hBridge19
theorem q11EdgeS002G021082F00LogP2_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F00LogP2 := by
  have hBridge1 : q11EdgeS002G021082F00LogP2 = N3.frac (8173838132882601557785095255720815578322961) (25742673477916211717242510028373805895623650842641) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP1 = N3.frac (2858992503117593268969) (5073723827517241967334121) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25742673477916211717242510028373805895623650842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2858992503117593268969 : Int) * (2858992503117593268969 : Int) * (25742673477916211717242510028373805895623650842641 : Int) = (8173838132882601557785095255720815578322961 : Int) * 5073723827517241967334121 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP1 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (8173838132882601557785095255720815578322961) (25742673477916211717242510028373805895623650842641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25742673477916211717242510028373805895623650842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25742673477916211717242510028373805895623650842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8173838132882601557785095255720815578322961 : Int) * 25742673477916211717242510028373805895623650842641 = (8173838132882601557785095255720815578322961 : Int) * 25742673477916211717242510028373805895623650842641 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP1 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 1 q11EdgeS002G021082F00LogP1 q11EdgeS002G021082F00LogP2 q11EdgeS002G021082F00LogP1_exact hBridge19
theorem q11EdgeS002G021082F00LogP3_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F00LogP3 := by
  have hBridge1 : q11EdgeS002G021082F00LogP3 = N3.frac (23368941943608063978912841149531760701776218514035160238821497209) (130611215808899632773507190083176431313568870170955127560327508158041053561) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP2 = N3.frac (8173838132882601557785095255720815578322961) (25742673477916211717242510028373805895623650842641) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (25742673477916211717242510028373805895623650842641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130611215808899632773507190083176431313568870170955127560327508158041053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8173838132882601557785095255720815578322961 : Int) * (2858992503117593268969 : Int) * (130611215808899632773507190083176431313568870170955127560327508158041053561 : Int) = (23368941943608063978912841149531760701776218514035160238821497209 : Int) * 25742673477916211717242510028373805895623650842641 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP2 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (23368941943608063978912841149531760701776218514035160238821497209) (130611215808899632773507190083176431313568870170955127560327508158041053561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130611215808899632773507190083176431313568870170955127560327508158041053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130611215808899632773507190083176431313568870170955127560327508158041053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23368941943608063978912841149531760701776218514035160238821497209 : Int) * 130611215808899632773507190083176431313568870170955127560327508158041053561 = (23368941943608063978912841149531760701776218514035160238821497209 : Int) * 130611215808899632773507190083176431313568870170955127560327508158041053561 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP2 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 2 q11EdgeS002G021082F00LogP2 q11EdgeS002G021082F00LogP3 q11EdgeS002G021082F00LogP2_exact hBridge19
theorem q11EdgeS002G021082F00LogP4_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F00LogP4 := by
  have hBridge1 : q11EdgeS002G021082F00LogP4 = N3.frac (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521) (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP3 = N3.frac (23368941943608063978912841149531760701776218514035160238821497209) (130611215808899632773507190083176431313568870170955127560327508158041053561) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (130611215808899632773507190083176431313568870170955127560327508158041053561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23368941943608063978912841149531760701776218514035160238821497209 : Int) * (2858992503117593268969 : Int) * (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 : Int) = (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521 : Int) * 130611215808899632773507190083176431313568870170955127560327508158041053561 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP3 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521) (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521 : Int) * 662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 = (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521 : Int) * 662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP3 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 3 q11EdgeS002G021082F00LogP3 q11EdgeS002G021082F00LogP4 q11EdgeS002G021082F00LogP3_exact hBridge19
theorem q11EdgeS002G021082F00LogP5_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F00LogP5 := by
  have hBridge1 : q11EdgeS002G021082F00LogP5 = N3.frac (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849) (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP4 = N3.frac (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521) (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66811629822565733961551811634730863880273086999928438460963004175253174723877219807521 : Int) * (2858992503117593268969 : Int) * (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 : Int) = (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849 : Int) * 662685237790610747675390216879462250089665351790296342654771458983419184756086786710916829343854881 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP4 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849) (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849 : Int) * 3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 = (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849 : Int) * 3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP4 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 4 q11EdgeS002G021082F00LogP4 q11EdgeS002G021082F00LogP5 q11EdgeS002G021082F00LogP4_exact hBridge19
theorem q11EdgeS002G021082F00LogP6_exact : (q11EdgeS002G021082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F00LogP6 := by
  have hBridge1 : q11EdgeS002G021082F00LogP6 = N3.frac (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681) (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721) := rfl
  have hBridge2 : q11EdgeS002G021082F00LogP5 = N3.frac (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849) (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601) := rfl
  have hBridge3 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hInt4 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge8 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge10 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge9.trans hBridge8
  have hInt11 : (3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191013948783783251576751353809187374346606375383660847229144609245098711619252883111161688230420751362115849 : Int) * (2858992503117593268969 : Int) * (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 : Int) = (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681 : Int) * 3362281881122151203481007496498821372122306692627370900512439315476912711310071167170819424268161840205806646948189063694601 * 5073723827517241967334121 := rfl
  have hBridge15 : (q11EdgeS002G021082F00LogP5 * (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681) (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681 : Int) * 17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 = (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681 : Int) * 17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 := rfl
  have hBridge19 : (q11EdgeS002G021082F00LogP5 * (q11EdgeS002G021082F00LogY ^ 2)) = q11EdgeS002G021082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00LogY ^ 2) 5 q11EdgeS002G021082F00LogP5 q11EdgeS002G021082F00LogP6 q11EdgeS002G021082F00LogP5_exact hBridge19
def q11EdgeS002G021082F00LogPositive : QI := ⟨((2338580252781 : Rat) / 1099511627776), ((2338580252783 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082F00LogPositive_exact : logPos q11EdgeS002G021082F00LogArgument q11EdgeS002G021082F00LogK = q11EdgeS002G021082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082F00LogArgument q11EdgeS002G021082F00LogK q11EdgeS002G021082F00LogDown q11EdgeS002G021082F00LogUp q11EdgeS002G021082F00LogY q11EdgeS002G021082F00LogH0 q11EdgeS002G021082F00LogP6 q11EdgeS002G021082F00LogPositive
    q11EdgeS002G021082F00LogDown_exact q11EdgeS002G021082F00LogUp_exact q11EdgeS002G021082F00LogY_exact q11EdgeS002G021082F00LogH0_exact q11EdgeS002G021082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00LogDown = N3.frac (1152981175213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F00LogUp = N3.frac (576490587607) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G021082F00LogY = N3.frac (53469547437) (2252492802989) := rfl
  have hBridge7 : q11EdgeS002G021082F00LogH0 = N3.frac (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332) (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385) := rfl
  have hBridge8 : q11EdgeS002G021082F00LogP6 = N3.frac (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681) (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1152981175213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1152981175212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252492802989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252492802988 rfl
  have hInt15 : (0 : Int) * 2252492802989 ≤ (53469547437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53469547437 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G021082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53469547437 : Int) * (1294721748359541825251603208547209806880863915198464575365727285606303445322100284443934392423162078322761188336161494965716332 : Int) * (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) = (69228185941626098556876162219716438623007962121245846882081816721731489375866576903546143162586038124418388756562878157562206102559641084 : Int) * 2252492802989 * 1294478524232028213340187886152046228267088076661537796697289136458611393854377399360765478343242308479235559075052789522421385 := rfl
  have hBridge21 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0) = N3.frac (69228185941626098556876162219716438623007962121245846882081816721731489375866576903546143162586038124418388756562878157562206102559641084) (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (69228185941626098556876162219716438623007962121245846882081816721731489375866576903546143162586038124418388756562878157562206102559641084 : Int) * (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) = (138456371883252197113752324439432877246015924242491693764163633443462978751733153807092286325172076248836777513125756315124412205119282168 : Int) * 1 * 2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) = N3.frac (138456371883252197113752324439432877246015924242491693764163633443462978751733153807092286325172076248836777513125756315124412205119282168) (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38425927262269754758934709089489276251784562279776304103532269637502071721260453752140306329075163552100957162798681895676722375776946396135173010863664072375069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53469547437 : Int) * (546107447563724238891057263963629511074920804328749485055613771510692926425158280116344752074115818610044239571444409148394789681 : Int) * (38425927262269754758934709089489276251784562279776304103532269637502071721260453752140306329075163552100957162798681895676722375776946396135173010863664072375069 : Int) = (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 2252492802989 * 17059289695078953353521803717114036920042854710020920544243132821893747103928609076352072601456847518600920690934297304068677926036286586670870780721 := rfl
  have hBridge31 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) = N3.frac (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597) (38425927262269754758934709089489276251784562279776304103532269637502071721260453752140306329075163552100957162798681895676722375776946396135173010863664072375069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252492802989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53469547437 : Int) * (53469547437 : Int) * (5073723827517241967334121 : Int) = (2858992503117593268969 : Int) * 2252492802989 * 2252492802989 := rfl
  have hBridge36 : (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) = N3.frac (2858992503117593268969) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G021082F00LogY ^ 2) = (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogY) := pow_two q11EdgeS002G021082F00LogY
  have hBridge38 : (q11EdgeS002G021082F00LogY ^ 2) = N3.frac (2858992503117593268969) (5073723827517241967334121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5073723827517241967334121 - (2858992503117593268969 : Int) * 1) * (5073723827517241967334121 : Int) = (5070864835014124374065152 : Int) * 1 * 5073723827517241967334121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2)) = N3.frac (5070864835014124374065152) (5073723827517241967334121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38425927262269754758934709089489276251784562279776304103532269637502071721260453752140306329075163552100957162798681895676722375776946396135173010863664072375069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5073723827517241967334121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38404274637550145335106394749479476133413889666227123566896782389261929851406138590921104272138257289989910637604078685158750225325577613167469493615245947568128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5070864835014124374065152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 5073723827517241967334121 * (38404274637550145335106394749479476133413889666227123566896782389261929851406138590921104272138257289989910637604078685158750225325577613167469493615245947568128 : Int) = (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 38425927262269754758934709089489276251784562279776304103532269637502071721260453752140306329075163552100957162798681895676722375776946396135173010863664072375069 * (5070864835014124374065152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))) = N3.frac (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597) (38404274637550145335106394749479476133413889666227123566896782389261929851406138590921104272138257289989910637604078685158750225325577613167469493615245947568128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38404274637550145335106394749479476133413889666227123566896782389261929851406138590921104272138257289989910637604078685158750225325577613167469493615245947568128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * (19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 : Int) = (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 1 * 38404274637550145335106394749479476133413889666227123566896782389261929851406138590921104272138257289989910637604078685158750225325577613167469493615245947568128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2)))) = N3.frac (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597) (19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G021082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G021082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G021082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G021082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((576490587607 : Int) * 1099511627776 - (1152981175213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152981175213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1152981175213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1152981175213 : Int) = (1 : Int) * 1099511627776 * (1152981175213 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) / q11EdgeS002G021082F00LogDown) = N3.frac (1) (1152981175213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((138456371883252197113752324439432877246015924242491693764163633443462978751733153807092286325172076248836777513125756315124412205119282168 : Int) * 19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 - (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765) * (150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360 : Int) = (7164219871085937768839937896860770018066697486921633867000385029417699274524068942246915766346458161929721026652292691103536014887478468665553549142003635241427 : Int) * 2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 * 19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) = N3.frac (7164219871085937768839937896860770018066697486921633867000385029417699274524068942246915766346458161929721026652292691103536014887478468665553549142003635241427) (150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G021082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7164219871085937768839937896860770018066697486921633867000385029417699274524068942246915766346458161929721026652292691103536014887478468665553549142003635241427 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360) * (14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000 : Int) = (30603194246716999527539971690692674142723669027727531949451143458998796378616859709149467488212516577671976481413931888502002079716927233468676473752230292545962466906643463011 : Int) * 150873936076089856673632265087240799095554566545892271155665930814957581559095544464332909640543153639246077504873166263123661599493340623157915867774180508303360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogK : Rat) * L2.lo)) = N3.frac (30603194246716999527539971690692674142723669027727531949451143458998796378616859709149467488212516577671976481413931888502002079716927233468676473752230292545962466906643463011) (14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((138456371883252197113752324439432877246015924242491693764163633443462978751733153807092286325172076248836777513125756315124412205119282168 : Int) * 19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 + (29200118073207543271772106650586718785113594808074265534070463138941474582230351488914229600072939903001847872433939385568531979251867597597 : Int) * 2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765) * (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) = (50149539097601564385091578266078219886361814140015976135365190634812064130416233541011972568470545797288612442574072227054955370180082613071413361711730882425659 : Int) * 2915803559456465388875169493878525426147238545936288185129844033719436891529738796773582889146037243272808306364966154094502396161045519765 * 19202137318775072667553197374739738066706944833113561783448391194630964925703069295460552136069128644994955318802039342579375112662788806583734746807622973784064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) = N3.frac (50149539097601564385091578266078219886361814140015976135365190634812064130416233541011972568470545797288612442574072227054955370180082613071413361711730882425659) (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152981175213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50149539097601564385091578266078219886361814140015976135365190634812064130416233541011972568470545797288612442574072227054955370180082613071413361711730882425659 : Int) * 1152981175213 + (1 : Int) * 1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520) * (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) = (50149539098517552933072444853943803444042464299705620228476556226931936030825336366239392183085580591391646834554302274646428980930823406481631525391401491280699 : Int) * 1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 * 1152981175213 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) / q11EdgeS002G021082F00LogDown)) = N3.frac (50149539098517552933072444853943803444042464299705620228476556226931936030825336366239392183085580591391646834554302274646428980930823406481631525391401491280699) (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G021082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50149539098517552933072444853943803444042464299705620228476556226931936030825336366239392183085580591391646834554302274646428980930823406481631525391401491280699 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520) * (100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000 : Int) = (214222359727106352168621441566591225055634006277787776741067720525254279385446977459364217042522079915815593673581725381622039584751966378275291130530551947044781304565458116683 : Int) * 1056117552532628996715425855610685593668881965821245898089661515704703070913668811250330367483802075474722542534112163841865631196453384362105411074419263558123520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) / q11EdgeS002G021082F00LogDown)) + ((q11EdgeS002G021082F00LogK : Rat) * L2.hi)) = N3.frac (214222359727106352168621441566591225055634006277787776741067720525254279385446977459364217042522079915815593673581725381622039584751966378275291130530551947044781304565458116683) (100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338580252781 : Int) * 14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000 ≤ (30603194246716999527539971690692674142723669027727531949451143458998796378616859709149467488212516577671976481413931888502002079716927233468676473752230292545962466906643463011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11349501829321329418337170947548256000453413800653894589567261728377017326308143473440888601196358445726161230560250630600779235950803180983332216277974069124085443694256193536 rfl
  have hInt114 : (30603194246716999527539971690692674142723669027727531949451143458998796378616859709149467488212516577671976481413931888502002079716927233468676473752230292545962466906643463011 : Int) * 1099511627776 < ((2338580252781 : Int)+1) * 14388459785088525454867578991626815709643799452389933696333497125144727855596117445405283893637004245686156988608662248909345779370626509013930880334299136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3038957955767196036530408044078559709190385651736039106766235396767710529287973971964395292440645799959995758048411618308566543419823328030598664056325066875914556305743806463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogK : Rat) * L2.lo))) = N3.frac (2338580252781) 1099511627776 := root129_rdn_cert (2338580252781 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338580252783 : Int)-1) * 100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000 < (214222359727106352168621441566591225055634006277787776741067720525254279385446977459364217042522079915815593673581725381622039584751966378275291130530551947044781304565458116683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74775655747417972793445954838425732347891013620776528506982745280731210269188927530522565077978742473581686808914343368109865585727956528314998873144270484699674217276671787007 rfl
  have hInt118 : (214222359727106352168621441566591225055634006277787776741067720525254279385446977459364217042522079915815593673581725381622039584751966378275291130530551947044781304565458116683 : Int) * 1099511627776 ≤ (2338580252783 : Int) * 100719218495619678184073052941387709967506596166729535874334479876013094989172822117836987255459029719803098920260635742365420455594385563097516162340093952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25943562748201705390627098102961977619615582545953007367351734595281884719983894587314422177480287246221412111346292374255554869866429034782517289195823467300325782723328212992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) / q11EdgeS002G021082F00LogDown)) + ((q11EdgeS002G021082F00LogK : Rat) * L2.hi))) = N3.frac (2338580252783) 1099511627776 := root129_rup_cert (2338580252783 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G021082F00LogPositive.lo = N3.frac (2338580252781) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G021082F00LogPositive.hi = N3.frac (2338580252783) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338580252781 : Int) * 1099511627776 = (2338580252781 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogK : Rat) * L2.lo))) = q11EdgeS002G021082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338580252783 : Int) * 1099511627776 = (2338580252783 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G021082F00LogY * q11EdgeS002G021082F00LogP6) / ((1 : Rat) - (q11EdgeS002G021082F00LogY ^ 2))))) + ((q11EdgeS002G021082F00LogUp - q11EdgeS002G021082F00LogDown) / q11EdgeS002G021082F00LogDown)) + ((q11EdgeS002G021082F00LogK : Rat) * L2.hi))) = q11EdgeS002G021082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G021082F00LogValue : QI := ⟨((2338580252781 : Rat) / 1099511627776), ((2338580252783 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G021082F00LogValue_exact : logI q11EdgeS002G021082F00LogArgument = q11EdgeS002G021082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082F00LogArgument q11EdgeS002G021082F00LogK q11EdgeS002G021082F00LogPositive q11EdgeS002G021082F00LogValue q11EdgeS002G021082F00LogK_exact q11EdgeS002G021082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00LogArgument = N3.frac (212286236169865927261115330985373554177249241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (212286236169865927261115330985373554177249241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212286236169865927261115330985373554177249240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F00LogPositive.lo = N3.frac (2338580252781) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G021082F00LogPositive.hi = N3.frac (2338580252783) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G021082F00LogValue.lo = N3.frac (2338580252781) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G021082F00LogValue.hi = N3.frac (2338580252783) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2338580252781 : Int) * 1099511627776 = (2338580252781 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G021082F00LogPositive.lo = q11EdgeS002G021082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2338580252783 : Int) * 1099511627776 = (2338580252783 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G021082F00LogPositive.hi = q11EdgeS002G021082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082F00AtanMagnitude : Rat := ((14542642874291477816421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082F00AtanReduced : Rat := ((893182176650000000000 : Rat) / 14542642874291477816421)
def q11EdgeS002G021082F00AtanRatio : Rat := ((893182176650000000000 : Rat) / 14542642874291477816421)
def q11EdgeS002G021082F00AtanDown : Rat := ((33764983347 : Rat) / 549755813888)
def q11EdgeS002G021082F00AtanUp : Rat := ((67529966695 : Rat) / 1099511627776)
def q11EdgeS002G021082F00AtanIndex : Nat := 0
theorem q11EdgeS002G021082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082F00AtanArgument = q11EdgeS002G021082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082F00AtanArgument = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (14542642874291477816421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14542642874291477816421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082F00AtanMagnitude = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14542642874291477816421 : Int) * 893182176650000000000 = (14542642874291477816421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082F00AtanArgument = q11EdgeS002G021082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082F00AtanMagnitude = q11EdgeS002G021082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G021082F00AtanMagnitude = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (14542642874291477816421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13649460697641477816420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (14542642874291477816421 : Int) = (893182176650000000000 : Int) * 1 * (14542642874291477816421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082F00AtanMagnitude) = N3.frac (893182176650000000000) (14542642874291477816421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082F00AtanReduced = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hInt14 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 14542642874291477816421 = (893182176650000000000 : Int) * 14542642874291477816421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082F00AtanMagnitude) = q11EdgeS002G021082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082F00AtanIndex_exact : atIdx q11EdgeS002G021082F00AtanReduced = q11EdgeS002G021082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G021082F00AtanReduced = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14542642874291477816421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14542642874291477816420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 14542642874291477816421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7397185461091477816420 rfl
  have hBridge13 : q11EdgeS002G021082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082F00AtanIndex]
theorem q11EdgeS002G021082F00AtanRatio_exact : (q11EdgeS002G021082F00AtanReduced - (q11EdgeS002G021082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082F00AtanReduced * ((q11EdgeS002G021082F00AtanIndex : Rat) / 4)) = q11EdgeS002G021082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G021082F00AtanReduced = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 14542642874291477816421) * (14542642874291477816421 : Int) = (893182176650000000000 : Int) * 14542642874291477816421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082F00AtanReduced - ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (14542642874291477816421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14542642874291477816421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082F00AtanReduced * ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082F00AtanReduced * ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (14542642874291477816421 : Int) = (893182176650000000000 : Int) * 14542642874291477816421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F00AtanReduced - ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F00AtanReduced * ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (14542642874291477816421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082F00AtanRatio = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hInt35 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14542642874291477816421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 14542642874291477816421 = (893182176650000000000 : Int) * 14542642874291477816421 := rfl
  have hBridge38 : ((q11EdgeS002G021082F00AtanReduced - ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F00AtanReduced * ((q11EdgeS002G021082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082F00AtanDown_exact : rdn q11EdgeS002G021082F00AtanRatio = q11EdgeS002G021082F00AtanDown := by
  have hBridge1 : q11EdgeS002G021082F00AtanRatio = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hInt2 : 0 < (14542642874291477816421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67529966694 : Int) * 14542642874291477816421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5312352839450023717826 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((67529966694 : Int)+1) * 14542642874291477816421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9230290034841454098594 rfl
  have hBridge5 : (rdn q11EdgeS002G021082F00AtanRatio) = N3.frac (67529966694) 1099511627776 := root129_rdn_cert (67529966694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67529966694 : Int) * 549755813888 = (33764983347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082F00AtanRatio) = q11EdgeS002G021082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082F00AtanUp_exact : rup q11EdgeS002G021082F00AtanRatio = q11EdgeS002G021082F00AtanUp := by
  have hBridge1 : q11EdgeS002G021082F00AtanRatio = N3.frac (893182176650000000000) (14542642874291477816421) := rfl
  have hInt2 : 0 < (14542642874291477816421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67529966695 : Int)-1) * 14542642874291477816421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5312352839450023717825 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (67529966695 : Int) * 14542642874291477816421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9230290034841454098595 rfl
  have hBridge5 : (rup q11EdgeS002G021082F00AtanRatio) = N3.frac (67529966695) 1099511627776 := root129_rup_cert (67529966695 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F00AtanUp = N3.frac (67529966695) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67529966695 : Int) * 1099511627776 = (67529966695 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082F00AtanRatio) = q11EdgeS002G021082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082F00AtanH0 : Rat := ((969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G021082F00AtanH1 : Rat := ((3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G021082F00AtanH2 : Rat := ((2120026995571935272540271712729832096167337218836616015133547874069482293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G021082F00AtanH3 : Rat := ((1001843518318420988545072684218624445267288195575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G021082F00AtanH4 : Rat := ((3314285337036421544540303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G021082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F00AtanP1 : Rat := ((1140074100423187322409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G021082F00AtanP2 : Rat := ((1299768954455739811632788523647698913563281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G021082F00AtanP3 : Rat := ((1481832921509114299167890907374040861624249259987163219570863929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G021082F00AtanP4 : Rat := ((1689399334966967032731911918876637328518928298920852446104122384678980552144391484961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G021082F00AtanP5 : Rat := ((1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G021082F00AtanP6 : Rat := ((2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G021082F00AtanH6_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 6 0 = q11EdgeS002G021082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082F00AtanH5_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 5 1 = q11EdgeS002G021082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1140074100423187322409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH6)) = q11EdgeS002G021082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 5 0 q11EdgeS002G021082F00AtanH6 q11EdgeS002G021082F00AtanH5 q11EdgeS002G021082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6cea199269adb5e2 : q11EdgeS002G021082F00AtanH4 = N3.frac (3314285337036421544540303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanH4_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 4 2 = q11EdgeS002G021082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH4 = N3.frac (3314285337036421544540303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cea199269adb5e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1140074100423187322409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1140074100423187322409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH5) = N3.frac (-1140074100423187322409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1140074100423187322409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314285337036421544540303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH5)) = N3.frac (3314285337036421544540303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314285337036421544540303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314285337036421544540303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH5)) = q11EdgeS002G021082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 4 1 q11EdgeS002G021082F00AtanH5 q11EdgeS002G021082F00AtanH4 q11EdgeS002G021082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba869c2ab5b99bbc : q11EdgeS002G021082F00AtanH3 = N3.frac (1001843518318420988545072684218624445267288195575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanH3_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 3 3 = q11EdgeS002G021082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH3 = N3.frac (1001843518318420988545072684218624445267288195575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba869c2ab5b99bbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH4 = N3.frac (3314285337036421544540303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cea199269adb5e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1140074100423187322409 : Int) * (3314285337036421544540303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-419836763796395388565805467688590106595061103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH4) = N3.frac (-419836763796395388565805467688590106595061103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-419836763796395388565805467688590106595061103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001843518318420988545072684218624445267288195575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH4)) = N3.frac (1001843518318420988545072684218624445267288195575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001843518318420988545072684218624445267288195575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001843518318420988545072684218624445267288195575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH4)) = q11EdgeS002G021082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 3 2 q11EdgeS002G021082F00AtanH4 q11EdgeS002G021082F00AtanH3 q11EdgeS002G021082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cbdc9cd735c72460 : q11EdgeS002G021082F00AtanH2 = N3.frac (2120026995571935272540271712729832096167337218836616015133547874069482293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanH2_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 2 4 = q11EdgeS002G021082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH2 = N3.frac (2120026995571935272540271712729832096167337218836616015133547874069482293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cbdc9cd735c72460
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH3 = N3.frac (1001843518318420988545072684218624445267288195575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba869c2ab5b99bbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1140074100423187322409 : Int) * (1001843518318420988545072684218624445267288195575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1142175847911674797926618570298348637520868918372608771301917372140175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH3) = N3.frac (-1142175847911674797926618570298348637520868918372608771301917372140175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1142175847911674797926618570298348637520868918372608771301917372140175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120026995571935272540271712729832096167337218836616015133547874069482293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH3)) = N3.frac (2120026995571935272540271712729832096167337218836616015133547874069482293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120026995571935272540271712729832096167337218836616015133547874069482293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120026995571935272540271712729832096167337218836616015133547874069482293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH3)) = q11EdgeS002G021082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 2 3 q11EdgeS002G021082F00AtanH3 q11EdgeS002G021082F00AtanH2 q11EdgeS002G021082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eab574efaecf9728 : q11EdgeS002G021082F00AtanH1 = N3.frac (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanH1_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 1 5 = q11EdgeS002G021082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH1 = N3.frac (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eab574efaecf9728
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH2 = N3.frac (2120026995571935272540271712729832096167337218836616015133547874069482293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cbdc9cd735c72460
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1140074100423187322409 : Int) * (2120026995571935272540271712729832096167337218836616015133547874069482293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2416987869849546638790489174178501119920552513954861279341802381827531910033789833995507603837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH2) = N3.frac (-2416987869849546638790489174178501119920552513954861279341802381827531910033789833995507603837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2416987869849546638790489174178501119920552513954861279341802381827531910033789833995507603837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH2)) = N3.frac (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH2)) = q11EdgeS002G021082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 1 4 q11EdgeS002G021082F00AtanH2 q11EdgeS002G021082F00AtanH1 q11EdgeS002G021082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed391d0abbff1c48 : q11EdgeS002G021082F00AtanH0 = N3.frac (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanH0_exact : hsum (-q11EdgeS002G021082F00AtanDown ^ 2) 0 6 = q11EdgeS002G021082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge8 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (-1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F00AtanH0 = N3.frac (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed391d0abbff1c48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F00AtanH1 = N3.frac (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eab574efaecf9728
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1140074100423187322409 : Int) * (3205073289630882538685516645271517481491961940533570245965142635868402538744690082680983803245449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1218007015822104708687034699298286898655822973457627402008675299708798996939327142883663824251978235869412948841655547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH1) = N3.frac (-1218007015822104708687034699298286898655822973457627402008675299708798996939327142883663824251978235869412948841655547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1218007015822104708687034699298286898655822973457627402008675299708798996939327142883663824251978235869412948841655547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH1)) = N3.frac (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F00AtanDown ^ 2)) * q11EdgeS002G021082F00AtanH1)) = q11EdgeS002G021082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F00AtanDown ^ 2) 0 5 q11EdgeS002G021082F00AtanH1 q11EdgeS002G021082F00AtanH0 q11EdgeS002G021082F00AtanH1_exact hBridge33
theorem q11EdgeS002G021082F00AtanP0_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b795fe709150ce7a : q11EdgeS002G021082F00AtanP1 = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP1_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP1 = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b795fe709150ce7a
  have hBridge2 : q11EdgeS002G021082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP0 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140074100423187322409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1140074100423187322409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP0 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 0 q11EdgeS002G021082F00AtanP0 q11EdgeS002G021082F00AtanP1 q11EdgeS002G021082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0c7e3af3de33fd6 : q11EdgeS002G021082F00AtanP2 = N3.frac (1299768954455739811632788523647698913563281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP2_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP2 = N3.frac (1299768954455739811632788523647698913563281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0c7e3af3de33fd6
  have hBridge2 : q11EdgeS002G021082F00AtanP1 = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b795fe709150ce7a
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140074100423187322409 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1299768954455739811632788523647698913563281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP1 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (1299768954455739811632788523647698913563281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1299768954455739811632788523647698913563281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1299768954455739811632788523647698913563281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP1 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 1 q11EdgeS002G021082F00AtanP1 q11EdgeS002G021082F00AtanP2 q11EdgeS002G021082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_06650038f7cd6338 : q11EdgeS002G021082F00AtanP3 = N3.frac (1481832921509114299167890907374040861624249259987163219570863929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP3_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP3 = N3.frac (1481832921509114299167890907374040861624249259987163219570863929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06650038f7cd6338
  have hBridge2 : q11EdgeS002G021082F00AtanP2 = N3.frac (1299768954455739811632788523647698913563281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0c7e3af3de33fd6
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1299768954455739811632788523647698913563281 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1481832921509114299167890907374040861624249259987163219570863929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP2 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (1481832921509114299167890907374040861624249259987163219570863929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1481832921509114299167890907374040861624249259987163219570863929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1481832921509114299167890907374040861624249259987163219570863929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP2 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 2 q11EdgeS002G021082F00AtanP2 q11EdgeS002G021082F00AtanP3 q11EdgeS002G021082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb029dd085b3a590 : q11EdgeS002G021082F00AtanP4 = N3.frac (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP4_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP4 = N3.frac (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb029dd085b3a590
  have hBridge2 : q11EdgeS002G021082F00AtanP3 = N3.frac (1481832921509114299167890907374040861624249259987163219570863929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06650038f7cd6338
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1481832921509114299167890907374040861624249259987163219570863929 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP3 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP3 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 3 q11EdgeS002G021082F00AtanP3 q11EdgeS002G021082F00AtanP4 q11EdgeS002G021082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e86b7d4cbbbc071 : q11EdgeS002G021082F00AtanP5 = N3.frac (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP5_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP5 = N3.frac (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e86b7d4cbbbc071
  have hBridge2 : q11EdgeS002G021082F00AtanP4 = N3.frac (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb029dd085b3a590
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1689399334966967032731911918876637328518928298920852446104122384678980552144391484961 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP4 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP4 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 4 q11EdgeS002G021082F00AtanP4 q11EdgeS002G021082F00AtanP5 q11EdgeS002G021082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_980e43bec2dac6fd : q11EdgeS002G021082F00AtanP6 = N3.frac (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanP6_exact : (q11EdgeS002G021082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G021082F00AtanP6 = N3.frac (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_980e43bec2dac6fd
  have hBridge2 : q11EdgeS002G021082F00AtanP5 = N3.frac (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e86b7d4cbbbc071
  have hBridge3 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33764983347 : Int) * (33764983347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1140074100423187322409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F00AtanDown ^ 2) = (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanDown) := pow_two q11EdgeS002G021082F00AtanDown
  have hBridge10 : (q11EdgeS002G021082F00AtanDown ^ 2) = N3.frac (1140074100423187322409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1926040427067995850615721087238148978614258887598425984219528544885324077492657857150345045767304981791049 : Int) * (1140074100423187322409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F00AtanP5 * (q11EdgeS002G021082F00AtanDown ^ 2)) = N3.frac (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F00AtanP5 * (q11EdgeS002G021082F00AtanDown ^ 2)) = q11EdgeS002G021082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F00AtanDown ^ 2) 5 q11EdgeS002G021082F00AtanP5 q11EdgeS002G021082F00AtanP6 q11EdgeS002G021082F00AtanP5_exact hBridge19
def q11EdgeS002G021082F00AtanSeries : QI := ⟨((128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Rat) / (5005 * 2 ^ 507)), ((128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G021082F00AtanShifted : QI := ⟨((128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Rat) / (5005 * 2 ^ 507)), ((128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G021082F00AtanPositive : QI := ⟨((60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Rat) / (95462799072265625 * 2 ^ 507)), ((60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G021082F00AtanValue : QI := ⟨((1659663579745 : Rat) / 1099511627776), ((1659663579747 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5b3379a08427b057 : q11EdgeS002G021082F00AtanSeries.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_052e791da255a187 : q11EdgeS002G021082F00AtanSeries.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanSeries_exact : atser q11EdgeS002G021082F00AtanRatio = q11EdgeS002G021082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082F00AtanRatio q11EdgeS002G021082F00AtanDown q11EdgeS002G021082F00AtanUp q11EdgeS002G021082F00AtanH0 q11EdgeS002G021082F00AtanP6 q11EdgeS002G021082F00AtanSeries
    q11EdgeS002G021082F00AtanDown_exact q11EdgeS002G021082F00AtanUp_exact q11EdgeS002G021082F00AtanH0_exact q11EdgeS002G021082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00AtanDown = N3.frac (33764983347) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082F00AtanUp = N3.frac (67529966695) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082F00AtanH0 = N3.frac (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ed391d0abbff1c48
  have hBridge7 : q11EdgeS002G021082F00AtanP6 = N3.frac (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_980e43bec2dac6fd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (33764983347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33764983347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33764983347 : Int) * (969647425663337863081868513368240357258508952650810978496237274180905785452751942322363856696112343153605900732318290693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (32740129179984023375393856451522282541526885360305044194970226664878956911188124187836520127018927706222652701227662189952650089471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) = N3.frac (32740129179984023375393856451522282541526885360305044194970226664878956911188124187836520127018927706222652701227662189952650089471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33764983347 : Int) * (2195828807268236899376844674984043543368641015622983087286401996939278223414136431412944093666829171409670930851140527433317041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) = N3.frac (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat)) = N3.frac (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((32740129179984023375393856451522282541526885360305044194970226664878956911188124187836520127018927706222652701227662189952650089471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) - ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat))) = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((32740129179984023375393856451522282541526885360305044194970226664878956911188124187836520127018927706222652701227662189952650089471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (74142123110274891469510075128241857732565036174531190772688010846202274183778062091044065002902495138941347494938748444742746542336316227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (128636259385403351486678481143777596442240987893435696720541934654542515765914093367859788098376853467957212941201274842931492136516410563469084533224634307 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) + ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat))) = N3.frac (128636259385403351486678481143777596442240987893435696720541934654542515765914093367859788098376853467957212941201274842931492136516410563469084533224634307) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67529966695 : Int) * 549755813888 - (33764983347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G021082F00AtanUp - q11EdgeS002G021082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((128636259385403351486678481143777596442240987893435696720541934654542515765914093367859788098376853467957212941201274842931492136516410563469084533224634307 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) + ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F00AtanUp - q11EdgeS002G021082F00AtanDown)) = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082F00AtanSeries.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b3379a08427b057
  have hBridge52 : q11EdgeS002G021082F00AtanSeries.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_052e791da255a187
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) - ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat))) = q11EdgeS002G021082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanH0) + ((q11EdgeS002G021082F00AtanDown * q11EdgeS002G021082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F00AtanUp - q11EdgeS002G021082F00AtanDown)) = q11EdgeS002G021082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d49b1dde2ffc24f8 : q11EdgeS002G021082F00AtanShifted.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51d7609abed15df1 : q11EdgeS002G021082F00AtanShifted.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanShifted_exact : atanS q11EdgeS002G021082F00AtanReduced = q11EdgeS002G021082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082F00AtanReduced q11EdgeS002G021082F00AtanRatio q11EdgeS002G021082F00AtanIndex q11EdgeS002G021082F00AtanSeries q11EdgeS002G021082F00AtanShifted
    q11EdgeS002G021082F00AtanIndex_exact q11EdgeS002G021082F00AtanRatio_exact q11EdgeS002G021082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00AtanSeries.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b3379a08427b057
  have hBridge5 : q11EdgeS002G021082F00AtanSeries.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_052e791da255a187
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082F00AtanSeries.lo) = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082F00AtanSeries.hi) = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082F00AtanShifted.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d49b1dde2ffc24f8
  have hBridge17 : q11EdgeS002G021082F00AtanShifted.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51d7609abed15df1
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082F00AtanSeries.lo) = q11EdgeS002G021082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082F00AtanSeries.hi) = q11EdgeS002G021082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e95b6a03a354152f : q11EdgeS002G021082F00AtanPositive.lo = N3.frac (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45a2327f2f4685a6 : q11EdgeS002G021082F00AtanPositive.hi = N3.frac (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F00AtanPositive_exact : atanP q11EdgeS002G021082F00AtanMagnitude = q11EdgeS002G021082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082F00AtanMagnitude q11EdgeS002G021082F00AtanReduced q11EdgeS002G021082F00AtanShifted q11EdgeS002G021082F00AtanPositive
    q11EdgeS002G021082F00AtanReduced_exact q11EdgeS002G021082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00AtanMagnitude = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (14542642874291477816421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13649460697641477816420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082F00AtanShifted.lo = N3.frac (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d49b1dde2ffc24f8
  have hBridge24 : q11EdgeS002G021082F00AtanShifted.hi = N3.frac (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51d7609abed15df1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (128636259387310620956201374346666377464593868430578242338710657873542769743321928518347205936353187946208284390866183752875662076407977594508493452653098947 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F00AtanShifted.hi) = N3.frac (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (128636259385403294397243686232111164919483139147205242645464080265525620796145741792108666589269043364027160706280017858093921033680108111554246934261139517 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F00AtanShifted.lo) = N3.frac (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082F00AtanPositive.lo = N3.frac (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e95b6a03a354152f
  have hBridge46 : q11EdgeS002G021082F00AtanPositive.hi = N3.frac (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45a2327f2f4685a6
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F00AtanShifted.hi) = q11EdgeS002G021082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F00AtanShifted.lo) = q11EdgeS002G021082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082F00AtanValue_exact : atanI q11EdgeS002G021082F00AtanArgument = q11EdgeS002G021082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082F00AtanArgument q11EdgeS002G021082F00AtanMagnitude q11EdgeS002G021082F00AtanPositive q11EdgeS002G021082F00AtanValue
    q11EdgeS002G021082F00AtanMagnitude_exact q11EdgeS002G021082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00AtanArgument = N3.frac (14542642874291477816421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (14542642874291477816421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14542642874291477816421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F00AtanPositive.lo = N3.frac (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e95b6a03a354152f
  have hBridge10 : q11EdgeS002G021082F00AtanPositive.hi = N3.frac (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_45a2327f2f4685a6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1659663579745 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7529914522272314027559596032863187835104378765042076496531943785724288626521139448477715805638773117490269220855161083140628592757460236354859607373491749133473697234944 rfl
  have hInt13 : (60375703341046736996459086682102865913578307227998652591806974320473278956236353468733661989908593746581759511649780924201991689683671069188682528726258252420765976920969 : Int) * 1099511627776 < ((1659663579745 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32468425303216431234686532953030693407191259517295665865196262506563674388628753488999742231693136810586361282217197694694167230026124705617575159679308250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G021082F00AtanPositive.lo) = N3.frac (1659663579745) 1099511627776 := root129_rdn_cert (1659663579745 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1659663579747 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7531111994389102862774088431310114369826458545193352907077895855844122589048618449756056217999772572853820808548735664186117033783606759376693400358663023354471207927807 rfl
  have hInt17 : (60375703341083116363704627547233636295184160852728784986552360928785929523879501235543584687428422507041339254926844333835007537258387063115893741543636096678662818724983 : Int) * 1099511627776 ≤ (1659663579747 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32467227831099642399472040554583766872469179737144389454650310436443840426101274487721401819332137355222809694523623113648678788999978182595741366694136976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G021082F00AtanPositive.hi) = N3.frac (1659663579747) 1099511627776 := root129_rup_cert (1659663579747 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082F00AtanValue.lo = N3.frac (1659663579745) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082F00AtanValue.hi = N3.frac (1659663579747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659663579745 : Int) * 1099511627776 = (1659663579745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082F00AtanPositive.lo) = q11EdgeS002G021082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659663579747 : Int) * 1099511627776 = (1659663579747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082F00AtanPositive.hi) = q11EdgeS002G021082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082F00 : EV := ⟨⟨((496408438115 : Rat) / 1099511627776), ((496408438119 : Rat) / 1099511627776)⟩, ⟨((2338580252781 : Rat) / 2199023255552), ((2338580252783 : Rat) / 2199023255552)⟩, ⟨((1659663579745 : Rat) / 1099511627776), ((1659663579747 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082F00AtU_exact : edge q11EdgeS002G021082F00U q11EdgeS002G021082Y = q11EdgeS002G021082F00 := by
  refine q11Edge082_exact q11EdgeS002G021082F00U q11EdgeS002G021082Y q11EdgeS002G021082F00LogArgument q11EdgeS002G021082F00AtanArgument q11EdgeS002G021082F00LogValue q11EdgeS002G021082F00AtanValue q11EdgeS002G021082F00
    q11EdgeS002G021082F00LogArgument_exact q11EdgeS002G021082F00AtanArgument_exact q11EdgeS002G021082F00LogValue_exact q11EdgeS002G021082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F00U = N3.frac (14542642874291477816421) (5030425598317546645000) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (14542642874291477816421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14542642874291477816421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082F00LogValue.lo = N3.frac (2338580252781) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G021082F00LogValue.hi = N3.frac (2338580252783) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2338580252781 : Int) * (2199023255552 : Int) = (2338580252781 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) = N3.frac (2338580252781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2338580252783 : Int) * (2199023255552 : Int) = (2338580252783 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) = N3.frac (2338580252783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082F00AtanValue.lo = N3.frac (1659663579745) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082F00AtanValue.hi = N3.frac (1659663579747) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2338580252781 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139556997229 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) - (1 : Rat)) = N3.frac (139556997229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14542642874291477816421 : Int) * (139556997229 : Int) * (11062022876024368877173515223040000 : Int) = (2029527571309832364964580467697409 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) - (1 : Rat))) = N3.frac (2029527571309832364964580467697409) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1659663579745 : Int) * (8642205371894038185291808768 : Int) = (2316221763536515549928515625 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.lo) = N3.frac (2316221763536515549928515625) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2029527571309832364964580467697409 : Int) * 8642205371894038185291808768 + (2316221763536515549928515625 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (4994291428636572268873080467697409 : Int) * 11062022876024368877173515223040000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.lo)) = N3.frac (4994291428636572268873080467697409) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2338580252783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139556997231 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) - (1 : Rat)) = N3.frac (139556997231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14542642874291477816421 : Int) * (139556997231 : Int) * (11062022876024368877173515223040000 : Int) = (2029527571338917650713163423330251 : Int) * 5030425598317546645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) - (1 : Rat))) = N3.frac (2029527571338917650713163423330251) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1659663579747 : Int) * (8642205371894038185291808768 : Int) = (2316221763539306744230546875 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.hi) = N3.frac (2316221763539306744230546875) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11062022876024368877173515223040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2029527571338917650713163423330251 : Int) * 8642205371894038185291808768 + (2316221763539306744230546875 : Int) * 11062022876024368877173515223040000) * (11062022876024368877173515223040000 : Int) = (4994291428669230283328263423330251 : Int) * 11062022876024368877173515223040000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.hi)) = N3.frac (4994291428669230283328263423330251) (11062022876024368877173515223040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (496408438115 : Int) * 11062022876024368877173515223040000 ≤ (4994291428636572268873080467697409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8264880677381274471947294038032384 rfl
  have hInt80 : (4994291428636572268873080467697409 : Int) * 1099511627776 < ((496408438115 : Int)+1) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2797142198643094405226221185007615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.lo))) = N3.frac (496408438115) 1099511627776 := root129_rdn_cert (496408438115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11062022876024368877173515223040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((496408438119 : Int)-1) * 11062022876024368877173515223040000 < (4994291428669230283328263423330251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10986678682858517188183643993931775 rfl
  have hInt84 : (4994291428669230283328263423330251 : Int) * 1099511627776 ≤ (496408438119 : Int) * 11062022876024368877173515223040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75344193165851688989871229108224 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.hi))) = N3.frac (496408438119) 1099511627776 := root129_rup_cert (496408438119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082F00.g.lo = N3.frac (496408438115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (496408438115 : Int) * 1099511627776 = (496408438115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.lo))) = q11EdgeS002G021082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082F00.g.hi = N3.frac (496408438119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (496408438119 : Int) * 1099511627776 = (496408438119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F00AtanValue.hi))) = q11EdgeS002G021082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082F00.l.lo = N3.frac (2338580252781) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2338580252781 : Int) * 2199023255552 = (2338580252781 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.lo) = q11EdgeS002G021082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082F00.l.hi = N3.frac (2338580252783) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2338580252783 : Int) * 2199023255552 = (2338580252783 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F00LogValue.hi) = q11EdgeS002G021082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082F00.a.lo = N3.frac (1659663579745) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659663579745 : Int) * 1099511627776 = (1659663579745 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082F00AtanValue.lo = q11EdgeS002G021082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082F00.a.hi = N3.frac (1659663579747) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659663579747 : Int) * 1099511627776 = (1659663579747 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082F00AtanValue.hi = q11EdgeS002G021082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082F00_exact : edge (q11EdgeS002G021082X + frequencyEdge 0) q11EdgeS002G021082Y = q11EdgeS002G021082F00 := by
  rw [q11EdgeS002G021082F00U_exact]
  exact q11EdgeS002G021082F00AtU_exact

end Li2Lean.P0.Q11Data
end
