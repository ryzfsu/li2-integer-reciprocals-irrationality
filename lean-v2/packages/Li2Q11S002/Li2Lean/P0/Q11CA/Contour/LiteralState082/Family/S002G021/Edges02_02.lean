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
def q11EdgeS002G021082P02U : Rat := ((9512217275973931171421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082P02LogArgument : Rat := ((91280051906022147258074686922215481287159241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082P02AtanArgument : Rat := ((9512217275973931171421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082P02U_exact : q11EdgeS002G021082X - pinnedEdge 2 = q11EdgeS002G021082P02U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (16 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (9512217275973931171421 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 2) = N3.frac (9512217275973931171421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P02U = N3.frac (9512217275973931171421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9512217275973931171421 : Int) * 5030425598317546645000 = (9512217275973931171421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 2) = q11EdgeS002G021082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P02LogArgument_exact : q11EdgeS002G021082P02U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P02LogArgument := by
  have hBridge1 : q11EdgeS002G021082P02U = N3.frac (9512217275973931171421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9512217275973931171421 : Int) * (9512217275973931171421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (90482277505336915452852186922215481287159241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082P02U * q11EdgeS002G021082P02U) = N3.frac (90482277505336915452852186922215481287159241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02U ^ 2) = (q11EdgeS002G021082P02U * q11EdgeS002G021082P02U) := pow_two q11EdgeS002G021082P02U
  have hBridge8 : (q11EdgeS002G021082P02U ^ 2) = N3.frac (90482277505336915452852186922215481287159241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90482277505336915452852186922215481287159241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P02U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P02LogArgument = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 = (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P02U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P02AtanArgument_exact : q11EdgeS002G021082P02U / q11EdgeS002G021082Y = q11EdgeS002G021082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P02U = N3.frac (9512217275973931171421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9512217275973931171421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (9512217275973931171421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P02U / q11EdgeS002G021082Y) = N3.frac (9512217275973931171421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P02AtanArgument = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9512217275973931171421 : Int) * 893182176650000000000 = (9512217275973931171421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P02U / q11EdgeS002G021082Y) = q11EdgeS002G021082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P02LogK : Int := 2
def q11EdgeS002G021082P02LogDown : Rat := ((495765450549 : Rat) / 549755813888)
def q11EdgeS002G021082P02LogUp : Rat := ((991530901099 : Rat) / 1099511627776)
def q11EdgeS002G021082P02LogY : Rat := ((-53990363339 : Rat) / 1045521264437)
theorem q11EdgeS002G021082P02LogK_exact : logRed q11EdgeS002G021082P02LogArgument = q11EdgeS002G021082P02LogK := by
  have hBridge1 : q11EdgeS002G021082P02LogArgument = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5614205375475749296501401148101724848445639 : Int) * 91280051906022147258074686922215481287159241 + (20251384248320714931286430366303467919222589 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P02LogArgument.num = (91280051906022147258074686922215481287159241 : Int) ∧ q11EdgeS002G021082P02LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-5614205375475749296501401148101724848445639) (20251384248320714931286430366303467919222589) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91280051906022147258074686922215481287159241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91280051906022147258074686922215481287159241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91280051906022147258074686922215481287159241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91280051906022147258074686922215481287159241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P02LogArgument / pow2z (2 : Int)) = N3.frac (91280051906022147258074686922215481287159241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101220726800833788588939493167003024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101220726800833788588939493167003024099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91280051906022147258074686922215481287159241 : Int) * 3 ≤ (4 : Int) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131042751485268712581533911901365652538522277 rfl
  have hBridge42 : (q11EdgeS002G021082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101220726800833788588939493167003024100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101220726800833788588939493167003024099999999 rfl
  have hInt45 : (2 : Int) * 101220726800833788588939493167003024100000000 ≤ (91280051906022147258074686922215481287159241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71398702116398864596345074432640395661477723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91280051906022147258074686922215481287159241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G021082P02LogDown_exact : rdn (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK) = q11EdgeS002G021082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogArgument = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91280051906022147258074686922215481287159241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK) = N3.frac (91280051906022147258074686922215481287159241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991530901098 : Int) * 101220726800833788588939493167003024100000000 ≤ (91280051906022147258074686922215481287159241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42977331516068601548801040307714297030678016 rfl
  have hInt18 : (91280051906022147258074686922215481287159241 : Int) * 1099511627776 < ((991530901098 : Int)+1) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58243395284765187040138452859288727069321983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK)) = N3.frac (991530901098) 1099511627776 := root129_rdn_cert (991530901098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P02LogDown = N3.frac (495765450549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991530901098 : Int) * 549755813888 = (495765450549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK)) = q11EdgeS002G021082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P02LogUp_exact : rup (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK) = q11EdgeS002G021082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G021082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogArgument = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101220726800833788588939493167003024100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91280051906022147258074686922215481287159241 : Int) * 1 * (101220726800833788588939493167003024100000000 : Int) = (91280051906022147258074686922215481287159241 : Int) * 25305181700208447147234873291750756025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK) = N3.frac (91280051906022147258074686922215481287159241) (101220726800833788588939493167003024100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101220726800833788588939493167003024100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991530901099 : Int)-1) * 101220726800833788588939493167003024100000000 < (91280051906022147258074686922215481287159241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42977331516068601548801040307714297030678015 rfl
  have hInt18 : (91280051906022147258074686922215481287159241 : Int) * 1099511627776 ≤ (991530901099 : Int) * 101220726800833788588939493167003024100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58243395284765187040138452859288727069321984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK)) = N3.frac (991530901099) 1099511627776 := root129_rup_cert (991530901099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P02LogUp = N3.frac (991530901099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991530901099 : Int) * 1099511627776 = (991530901099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P02LogArgument / pow2z q11EdgeS002G021082P02LogK)) = q11EdgeS002G021082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P02LogY_exact : logCoordinate q11EdgeS002G021082P02LogDown = q11EdgeS002G021082P02LogY := by
  have hBridge1 : q11EdgeS002G021082P02LogDown = N3.frac (495765450549) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((495765450549 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53990363339 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P02LogDown - (1 : Rat)) = N3.frac (-53990363339) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((495765450549 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1045521264437 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P02LogDown + (1 : Rat)) = N3.frac (1045521264437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53990363339 : Int) * 549755813888 * (1045521264437 : Int) = (-53990363339 : Int) * 549755813888 * (1045521264437 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P02LogDown - (1 : Rat)) / (q11EdgeS002G021082P02LogDown + (1 : Rat))) = N3.frac (-53990363339) (1045521264437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P02LogDown = ((q11EdgeS002G021082P02LogDown - (1 : Rat)) / (q11EdgeS002G021082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P02LogDown = N3.frac (-53990363339) (1045521264437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt23 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53990363339 : Int) * 1045521264437 = (-53990363339 : Int) * 1045521264437 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P02LogDown = q11EdgeS002G021082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P02LogH0 : Rat := ((492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212 : Rat) / 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435)
def q11EdgeS002G021082P02LogH1 : Rat := ((150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737 : Rat) / 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115)
def q11EdgeS002G021082P02LogH2 : Rat := ((82445304005517031148732702756966325399967799964773744963542765943389935392 : Rat) / 411441197090126983013625155184921719132876715980752365261028021059386030835)
def q11EdgeS002G021082P02LogH3 : Rat := ((10776451368484325597876086439691548305745634156445 : Rat) / 75278686065395858146424390065980727126242426198543)
def q11EdgeS002G021082P02LogH4 : Rat := ((1095499681117333746114268 : Rat) / 9838032429509489528342721)
def q11EdgeS002G021082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P02LogP1 : Rat := ((2914959333477235228921 : Rat) / 1093114714389943280926969)
def q11EdgeS002G021082P02LogP2 : Rat := ((8496987915826047458387074403109279274824241 : Rat) / 1194899778815807272165466508983821065495911526961)
def q11EdgeS002G021082P02LogP3 : Rat := ((24768374231680417416474546095526763515247709566491320525675073961 : Rat) / 1306162530444847565122619540269592759151989574542071000828660384315511209)
def q11EdgeS002G021082P02LogP4 : Rat := ((72198803641693877767945227594358514262723480527998730178796429989912357992841441226081 : Rat) / 1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521)
def q11EdgeS002G021082P02LogP5 : Rat := ((210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601 : Rat) / 1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849)
def q11EdgeS002G021082P02LogP6 : Rat := ((613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521 : Rat) / 1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681)
theorem q11EdgeS002G021082P02LogH6_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 6 0 = q11EdgeS002G021082P02LogH6 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P02LogH5_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 5 1 = q11EdgeS002G021082P02LogH5 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1093114714389943280926969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH6)) = q11EdgeS002G021082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 5 0 q11EdgeS002G021082P02LogH6 q11EdgeS002G021082P02LogH5 q11EdgeS002G021082P02LogH6_exact hBridge32
theorem q11EdgeS002G021082P02LogH4_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 4 2 = q11EdgeS002G021082P02LogH4 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH4 = N3.frac (1095499681117333746114268) (9838032429509489528342721) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (1 : Int) * (1093114714389943280926969 : Int) = (264996303043385020811 : Int) * 1093114714389943280926969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH5) = N3.frac (264996303043385020811) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9838032429509489528342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1093114714389943280926969 + (264996303043385020811 : Int) * 9) * (9838032429509489528342721 : Int) = (1095499681117333746114268 : Int) * 9 * 1093114714389943280926969 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH5)) = N3.frac (1095499681117333746114268) (9838032429509489528342721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9838032429509489528342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9838032429509489528342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1095499681117333746114268 : Int) * 9838032429509489528342721 = (1095499681117333746114268 : Int) * 9838032429509489528342721 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH5)) = q11EdgeS002G021082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 4 1 q11EdgeS002G021082P02LogH5 q11EdgeS002G021082P02LogH4 q11EdgeS002G021082P02LogH5_exact hBridge32
theorem q11EdgeS002G021082P02LogH3_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 3 3 = q11EdgeS002G021082P02LogH3 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH3 = N3.frac (10776451368484325597876086439691548305745634156445) (75278686065395858146424390065980727126242426198543) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH4 = N3.frac (1095499681117333746114268) (9838032429509489528342721) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9838032429509489528342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10754098009342265449489198580854389589463203742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (1095499681117333746114268 : Int) * (10754098009342265449489198580854389589463203742649 : Int) = (3193337020294306912412551262451245183204344828 : Int) * 1093114714389943280926969 * 9838032429509489528342721 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH4) = N3.frac (3193337020294306912412551262451245183204344828) (10754098009342265449489198580854389589463203742649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10754098009342265449489198580854389589463203742649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75278686065395858146424390065980727126242426198543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10754098009342265449489198580854389589463203742649 + (3193337020294306912412551262451245183204344828 : Int) * 7) * (75278686065395858146424390065980727126242426198543 : Int) = (10776451368484325597876086439691548305745634156445 : Int) * 7 * 10754098009342265449489198580854389589463203742649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH4)) = N3.frac (10776451368484325597876086439691548305745634156445) (75278686065395858146424390065980727126242426198543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75278686065395858146424390065980727126242426198543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75278686065395858146424390065980727126242426198543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10776451368484325597876086439691548305745634156445 : Int) * 75278686065395858146424390065980727126242426198543 = (10776451368484325597876086439691548305745634156445 : Int) * 75278686065395858146424390065980727126242426198543 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH4)) = q11EdgeS002G021082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 3 2 q11EdgeS002G021082P02LogH4 q11EdgeS002G021082P02LogH3 q11EdgeS002G021082P02LogH4_exact hBridge32
theorem q11EdgeS002G021082P02LogH2_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 2 4 = q11EdgeS002G021082P02LogH2 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH2 = N3.frac (82445304005517031148732702756966325399967799964773744963542765943389935392) (411441197090126983013625155184921719132876715980752365261028021059386030835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH3 = N3.frac (10776451368484325597876086439691548305745634156445) (75278686065395858146424390065980727126242426198543) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75278686065395858146424390065980727126242426198543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82288239418025396602725031036984343826575343196150473052205604211877206167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (10776451368484325597876086439691548305745634156445 : Int) * (82288239418025396602725031036984343826575343196150473052205604211877206167 : Int) = (31412917498326909201534343996396314678491353724654382267432346302545845 : Int) * 1093114714389943280926969 * 75278686065395858146424390065980727126242426198543 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH3) = N3.frac (31412917498326909201534343996396314678491353724654382267432346302545845) (82288239418025396602725031036984343826575343196150473052205604211877206167) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82288239418025396602725031036984343826575343196150473052205604211877206167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (411441197090126983013625155184921719132876715980752365261028021059386030835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82288239418025396602725031036984343826575343196150473052205604211877206167 + (31412917498326909201534343996396314678491353724654382267432346302545845 : Int) * 5) * (411441197090126983013625155184921719132876715980752365261028021059386030835 : Int) = (82445304005517031148732702756966325399967799964773744963542765943389935392 : Int) * 5 * 82288239418025396602725031036984343826575343196150473052205604211877206167 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH3)) = N3.frac (82445304005517031148732702756966325399967799964773744963542765943389935392) (411441197090126983013625155184921719132876715980752365261028021059386030835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (411441197090126983013625155184921719132876715980752365261028021059386030835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (411441197090126983013625155184921719132876715980752365261028021059386030835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82445304005517031148732702756966325399967799964773744963542765943389935392 : Int) * 411441197090126983013625155184921719132876715980752365261028021059386030835 = (82445304005517031148732702756966325399967799964773744963542765943389935392 : Int) * 411441197090126983013625155184921719132876715980752365261028021059386030835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH3)) = q11EdgeS002G021082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 2 3 q11EdgeS002G021082P02LogH3 q11EdgeS002G021082P02LogH2 q11EdgeS002G021082P02LogH3_exact hBridge32
theorem q11EdgeS002G021082P02LogH1_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 1 5 = q11EdgeS002G021082P02LogH1 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH1 = N3.frac (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737) (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH2 = N3.frac (82445304005517031148732702756966325399967799964773744963542765943389935392) (411441197090126983013625155184921719132876715980752365261028021059386030835) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411441197090126983013625155184921719132876715980752365261028021059386030835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (82445304005517031148732702756966325399967799964773744963542765943389935392 : Int) * (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) = (240324708412249956967984461630963559990610968536536109017058264244965844533344631879568519872032 : Int) * 1093114714389943280926969 * 411441197090126983013625155184921719132876715980752365261028021059386030835 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH2) = N3.frac (240324708412249956967984461630963559990610968536536109017058264244965844533344631879568519872032) (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 + (240324708412249956967984461630963559990610968536536109017058264244965844533344631879568519872032 : Int) * 3) * (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) = (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737 : Int) * 3 * 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH2)) = N3.frac (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737) (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737 : Int) * 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 = (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737 : Int) * 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH2)) = q11EdgeS002G021082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 1 4 q11EdgeS002G021082P02LogH2 q11EdgeS002G021082P02LogH1 q11EdgeS002G021082P02LogH2_exact hBridge32
theorem q11EdgeS002G021082P02LogH0_exact : hsum (q11EdgeS002G021082P02LogY ^ 2) 0 6 = q11EdgeS002G021082P02LogH0 := by
  have hBridge1 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt2 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge6 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge8 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P02LogH0 = N3.frac (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212) (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P02LogH1 = N3.frac (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737) (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115) := rfl
  have hInt19 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2914959333477235228921 : Int) * (150157800256889089811123159798779803274256390156897787704076648697552332540950729129672584658901737 : Int) * (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) = (437703881353229242070678919251222279384893166834799634297625076090445944442270816482252206708879398831530144157639535777 : Int) * 1093114714389943280926969 * 449752426645430519562465526011446519142797337565083754785178771299922100089252153493379048417089115 := rfl
  have hBridge23 : ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH1) = N3.frac (437703881353229242070678919251222279384893166834799634297625076090445944442270816482252206708879398831530144157639535777) (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 + (437703881353229242070678919251222279384893166834799634297625076090445944442270816482252206708879398831530144157639535777 : Int) * 1) * (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) = (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212 : Int) * 1 * 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH1)) = N3.frac (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212) (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212 : Int) * 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 = (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212 : Int) * 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P02LogY ^ 2) * q11EdgeS002G021082P02LogH1)) = q11EdgeS002G021082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 0 5 q11EdgeS002G021082P02LogH1 q11EdgeS002G021082P02LogH0 q11EdgeS002G021082P02LogH1_exact hBridge32
theorem q11EdgeS002G021082P02LogP0_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P02LogP0 := by
  have hBridge1 : q11EdgeS002G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P02LogP1_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P02LogP1 := by
  have hBridge1 : q11EdgeS002G021082P02LogP1 = N3.frac (2914959333477235228921) (1093114714389943280926969) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2914959333477235228921 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP0 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2914959333477235228921 : Int) * 1093114714389943280926969 = (2914959333477235228921 : Int) * 1093114714389943280926969 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP0 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 0 q11EdgeS002G021082P02LogP0 q11EdgeS002G021082P02LogP1 q11EdgeS002G021082P02LogP0_exact hBridge19
theorem q11EdgeS002G021082P02LogP2_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P02LogP2 := by
  have hBridge1 : q11EdgeS002G021082P02LogP2 = N3.frac (8496987915826047458387074403109279274824241) (1194899778815807272165466508983821065495911526961) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP1 = N3.frac (2914959333477235228921) (1093114714389943280926969) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1194899778815807272165466508983821065495911526961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2914959333477235228921 : Int) * (2914959333477235228921 : Int) * (1194899778815807272165466508983821065495911526961 : Int) = (8496987915826047458387074403109279274824241 : Int) * 1093114714389943280926969 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP1 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (8496987915826047458387074403109279274824241) (1194899778815807272165466508983821065495911526961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1194899778815807272165466508983821065495911526961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194899778815807272165466508983821065495911526961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8496987915826047458387074403109279274824241 : Int) * 1194899778815807272165466508983821065495911526961 = (8496987915826047458387074403109279274824241 : Int) * 1194899778815807272165466508983821065495911526961 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP1 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 1 q11EdgeS002G021082P02LogP1 q11EdgeS002G021082P02LogP2 q11EdgeS002G021082P02LogP1_exact hBridge19
theorem q11EdgeS002G021082P02LogP3_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P02LogP3 := by
  have hBridge1 : q11EdgeS002G021082P02LogP3 = N3.frac (24768374231680417416474546095526763515247709566491320525675073961) (1306162530444847565122619540269592759151989574542071000828660384315511209) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP2 = N3.frac (8496987915826047458387074403109279274824241) (1194899778815807272165466508983821065495911526961) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1194899778815807272165466508983821065495911526961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1306162530444847565122619540269592759151989574542071000828660384315511209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8496987915826047458387074403109279274824241 : Int) * (2914959333477235228921 : Int) * (1306162530444847565122619540269592759151989574542071000828660384315511209 : Int) = (24768374231680417416474546095526763515247709566491320525675073961 : Int) * 1194899778815807272165466508983821065495911526961 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP2 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (24768374231680417416474546095526763515247709566491320525675073961) (1306162530444847565122619540269592759151989574542071000828660384315511209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1306162530444847565122619540269592759151989574542071000828660384315511209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1306162530444847565122619540269592759151989574542071000828660384315511209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24768374231680417416474546095526763515247709566491320525675073961 : Int) * 1306162530444847565122619540269592759151989574542071000828660384315511209 = (24768374231680417416474546095526763515247709566491320525675073961 : Int) * 1306162530444847565122619540269592759151989574542071000828660384315511209 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP2 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 2 q11EdgeS002G021082P02LogP2 q11EdgeS002G021082P02LogP3 q11EdgeS002G021082P02LogP2_exact hBridge19
theorem q11EdgeS002G021082P02LogP4_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P02LogP4 := by
  have hBridge1 : q11EdgeS002G021082P02LogP4 = N3.frac (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081) (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP3 = N3.frac (24768374231680417416474546095526763515247709566491320525675073961) (1306162530444847565122619540269592759151989574542071000828660384315511209) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1306162530444847565122619540269592759151989574542071000828660384315511209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24768374231680417416474546095526763515247709566491320525675073961 : Int) * (2914959333477235228921 : Int) * (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 : Int) = (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081 : Int) * 1306162530444847565122619540269592759151989574542071000828660384315511209 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP3 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081) (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081 : Int) * 1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 = (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081 : Int) * 1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP3 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 3 q11EdgeS002G021082P02LogP3 q11EdgeS002G021082P02LogP4 q11EdgeS002G021082P02LogP3_exact hBridge19
theorem q11EdgeS002G021082P02LogP5_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P02LogP5 := by
  have hBridge1 : q11EdgeS002G021082P02LogP5 = N3.frac (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601) (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP4 = N3.frac (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081) (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72198803641693877767945227594358514262723480527998730178796429989912357992841441226081 : Int) * (2914959333477235228921 : Int) * (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 : Int) = (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601 : Int) * 1427785481414065141468144527020465140135864563698678586619615146983879682823022709502790629895521 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP4 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601) (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601 : Int) * 1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 = (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601 : Int) * 1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP4 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 4 q11EdgeS002G021082P02LogP4 q11EdgeS002G021082P02LogP5 q11EdgeS002G021082P02LogP4_exact hBridge19
theorem q11EdgeS002G021082P02LogP6_exact : (q11EdgeS002G021082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P02LogP6 := by
  have hBridge1 : q11EdgeS002G021082P02LogP6 = N3.frac (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521) (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681) := rfl
  have hBridge2 : q11EdgeS002G021082P02LogP5 = N3.frac (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601) (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849) := rfl
  have hBridge3 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hInt4 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge8 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge10 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge9.trans hBridge8
  have hInt11 : (1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210456576541245769512399255625774022504922555245649950113532772253051349309763680178576363246757332950688601 : Int) * (2914959333477235228921 : Int) * (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 : Int) = (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521 : Int) * 1560733318726043487775812824083307866308578781628088049481658736664768835612273365543517162164902173175811843452501205849 * 1093114714389943280926969 := rfl
  have hBridge15 : (q11EdgeS002G021082P02LogP5 * (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521) (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521 : Int) * 1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 = (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521 : Int) * 1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 := rfl
  have hBridge19 : (q11EdgeS002G021082P02LogP5 * (q11EdgeS002G021082P02LogY ^ 2)) = q11EdgeS002G021082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02LogY ^ 2) 5 q11EdgeS002G021082P02LogP5 q11EdgeS002G021082P02LogP6 q11EdgeS002G021082P02LogP5_exact hBridge19
def q11EdgeS002G021082P02LogPositive : QI := ⟨((88161803379 : Rat) / 68719476736), ((705294427033 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P02LogPositive_exact : logPos q11EdgeS002G021082P02LogArgument q11EdgeS002G021082P02LogK = q11EdgeS002G021082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P02LogArgument q11EdgeS002G021082P02LogK q11EdgeS002G021082P02LogDown q11EdgeS002G021082P02LogUp q11EdgeS002G021082P02LogY q11EdgeS002G021082P02LogH0 q11EdgeS002G021082P02LogP6 q11EdgeS002G021082P02LogPositive
    q11EdgeS002G021082P02LogDown_exact q11EdgeS002G021082P02LogUp_exact q11EdgeS002G021082P02LogY_exact q11EdgeS002G021082P02LogH0_exact q11EdgeS002G021082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02LogDown = N3.frac (495765450549) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082P02LogUp = N3.frac (991530901099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P02LogY = N3.frac (-53990363339) (1045521264437) := rfl
  have hBridge7 : q11EdgeS002G021082P02LogH0 = N3.frac (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212) (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435) := rfl
  have hBridge8 : q11EdgeS002G021082P02LogP6 = N3.frac (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521) (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (495765450549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495765450548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1045521264437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045521264436 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53990363339 : Int) * 1 < (0 : Int) * 1045521264437 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53990363338 rfl
  have hBridge16 : q11EdgeS002G021082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082P02LogY) = N3.frac (53990363339) (1045521264437) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53990363339) (1045521264437))
  have hInt18 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53990363339 : Int) * (492068699280056927891451718505493200166587209379682535221020127125492629162308380962690158288653063949212260831695519378212 : Int) * (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) = (-26566967861879401253463601434287527944387898762039128881055541333737316697839416692140472248883801363533572205136879418647981240169868 : Int) * 1045521264437 * 491630995398703698649381039586241977887202316212847735586722502049402183217866110146207906081944184550380730687537879842435 := rfl
  have hBridge22 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0) = N3.frac (-26566967861879401253463601434287527944387898762039128881055541333737316697839416692140472248883801363533572205136879418647981240169868) (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26566967861879401253463601434287527944387898762039128881055541333737316697839416692140472248883801363533572205136879418647981240169868 : Int) * (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) = (-53133935723758802506927202868575055888775797524078257762111082667474633395678833384280944497767602727067144410273758837295962480339736 : Int) * 1 * 514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) = N3.frac (-53133935723758802506927202868575055888775797524078257762111082667474633395678833384280944497767602727067144410273758837295962480339736) (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1783722589650480246963254241535768963726301931220023985855856527413940025329741203384084367075086212010236679576842707786380273523744157958708076083233198597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53990363339 : Int) * (613472362080570507770526452620375403556192303593467151236460787412259510904959465189581281949767790544744052863320423902820229521 : Int) * (1783722589650480246963254241535768963726301931220023985855856527413940025329741203384084367075086212010236679576842707786380273523744157958708076083233198597 : Int) = (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 1045521264437 * 1706060555938087342447690354087459553563017830991704434346618596945597558372103152533754004469330154204438449555534917681608735312035835004641681 := rfl
  have hBridge32 : ((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) = N3.frac (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619) (1783722589650480246963254241535768963726301931220023985855856527413940025329741203384084367075086212010236679576842707786380273523744157958708076083233198597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1045521264437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53990363339 : Int) * (-53990363339 : Int) * (1093114714389943280926969 : Int) = (2914959333477235228921 : Int) * 1045521264437 * 1045521264437 := rfl
  have hBridge37 : (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) = N3.frac (2914959333477235228921) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082P02LogY ^ 2) = (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogY) := pow_two q11EdgeS002G021082P02LogY
  have hBridge39 : (q11EdgeS002G021082P02LogY ^ 2) = N3.frac (2914959333477235228921) (1093114714389943280926969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1093114714389943280926969 - (2914959333477235228921 : Int) * 1) * (1093114714389943280926969 : Int) = (1090199755056466045698048 : Int) * 1 * 1093114714389943280926969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2)) = N3.frac (1090199755056466045698048) (1093114714389943280926969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1783722589650480246963254241535768963726301931220023985855856527413940025329741203384084367075086212010236679576842707786380273523744157958708076083233198597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1093114714389943280926969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1778966017679955057799924363974960143623293743953561959190844397218063862507273252794366524920087275042633844837195747489850560405435879986501569520414490624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1090199755056466045698048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 1093114714389943280926969 * (1778966017679955057799924363974960143623293743953561959190844397218063862507273252794366524920087275042633844837195747489850560405435879986501569520414490624 : Int) = (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 1783722589650480246963254241535768963726301931220023985855856527413940025329741203384084367075086212010236679576842707786380273523744157958708076083233198597 * (1090199755056466045698048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))) = N3.frac (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619) (1778966017679955057799924363974960143623293743953561959190844397218063862507273252794366524920087275042633844837195747489850560405435879986501569520414490624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1778966017679955057799924363974960143623293743953561959190844397218063862507273252794366524920087275042633844837195747489850560405435879986501569520414490624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * (889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 : Int) = (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 1 * 1778966017679955057799924363974960143623293743953561959190844397218063862507273252794366524920087275042633844837195747489850560405435879986501569520414490624 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2)))) = N3.frac (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619) (889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G021082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G021082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((991530901099 : Int) * 549755813888 - (495765450549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991530901098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (495765450549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (991530901098 : Int) = (1 : Int) * 1099511627776 * (495765450549 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) / q11EdgeS002G021082P02LogDown) = N3.frac (1) (991530901098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-53133935723758802506927202868575055888775797524078257762111082667474633395678833384280944497767602727067144410273758837295962480339736 : Int) * 889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 - (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095) * (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) = (-3218144650623771015635868897746340406751793208323502040439242769682391423950687918141563698804351511223220057866479037208467819124602004388685383765754906961 : Int) * 514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 * 889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) = N3.frac (-3218144650623771015635868897746340406751793208323502040439242769682391423950687918141563698804351511223220057866479037208467819124602004388685383765754906961) (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3218144650623771015635868897746340406751793208323502040439242769682391423950687918141563698804351511223220057866479037208467819124602004388685383765754906961 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920) * (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Int) = (3808959973403429257031928706835518736200285217521853483828695747921854994480142151647420914328005124950101550404389697895231239257726273107378687673550085428803768155013503 : Int) * 31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogK : Rat) * L2.lo)) = N3.frac (3808959973403429257031928706835518736200285217521853483828695747921854994480142151647420914328005124950101550404389697895231239257726273107378687673550085428803768155013503) (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-53133935723758802506927202868575055888775797524078257762111082667474633395678833384280944497767602727067144410273758837295962480339736 : Int) * 889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 + (33121595727164567706938446012284836672577575174366686842017781016813928576717194222652615929741365358189980150850092992492764618638163930619 : Int) * 514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095) * (10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640 : Int) = (-1072714883541256232374722665408866973686857449461644986669660188004770827568672247055521109533585308513368325323634654636619086539364176631720693031426587877 : Int) * 514010659945673619962609473635621264029675559407291669735182352411331294437891716929034004907480426366372941878194572491196815528984095 * 889483008839977528899962181987480071811646871976780979595422198609031931253636626397183262460043637521316922418597873744925280202717939993250784760207245312 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) = N3.frac (-1072714883541256232374722665408866973686857449461644986669660188004770827568672247055521109533585308513368325323634654636619086539364176631720693031426587877) (10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991530901098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1072714883541256232374722665408866973686857449461644986669660188004770827568672247055521109533585308513368325323634654636619086539364176631720693031426587877 : Int) * 991530901098 + (1 : Int) * 10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640) * (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) = (-3218144650592370880601330018136939190470922321012140112703809749927971630308462755041306914344407614728378299533517896005769728889212294224458695938665084591 : Int) * 10377301769799737837166225456520600837802546839729111428613258983772039197959093974633804728700509104415364094883641860357461602365042633254592488869084528640 * 991530901098 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) / q11EdgeS002G021082P02LogDown)) = N3.frac (-3218144650592370880601330018136939190470922321012140112703809749927971630308462755041306914344407614728378299533517896005769728889212294224458695938665084591) (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3218144650592370880601330018136939190470922321012140112703809749927971630308462755041306914344407614728378299533517896005769728889212294224458695938665084591 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920) * (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Int) = (3808959973406423807269279427262860163364731880429500190673239996578394383347892769342551169039890430387441770541524650042637843529108753855209217596157514758630843630059137 : Int) * 31131905309399213511498676369561802513407640519187334285839776951316117593877281923901414186101527313246092284650925581072384807095127899763777466607253585920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) / q11EdgeS002G021082P02LogDown)) + ((q11EdgeS002G021082P02LogK : Rat) * L2.hi)) = N3.frac (3808959973406423807269279427262860163364731880429500190673239996578394383347892769342551169039890430387441770541524650042637843529108753855209217596157514758630843630059137) (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410588854064 : Int) * 2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 ≤ (3808959973403429257031928706835518736200285217521853483828695747921854994480142151647420914328005124950101550404389697895231239257726273107378687673550085428803768155013503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2000907698618845582996497563878335096831987908836080038397472400961656717296453625937417222102907419450735367877234228592152308490059155803126566059602080601408978789859328 rfl
  have hInt115 : (3808959973403429257031928706835518736200285217521853483828695747921854994480142151647420914328005124950101550404389697895231239257726273107378687673550085428803768155013503 : Int) * 1099511627776 < ((1410588854064 : Int)+1) * 2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968062152817694401849491317191020153851571558402091947785672831364480595962411913985431878591894608561167659147123145701402455980530281659086708572589919398591021210140671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogK : Rat) * L2.lo))) = N3.frac (1410588854064) 1099511627776 := root129_rdn_cert (1410588854064 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410588854066 : Int)-1) * 2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 < (3808959973406423807269279427262860163364731880429500190673239996578394383347892769342551169039890430387441770541524650042637843529108753855209217596157514758630843630059137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2324480653108803369022975600508674214066220241768635477424851769676254657639723752625074196632994406334257521431779013659023404955597454135683216096462624766442486011789311 rfl
  have hInt119 : (3808959973406423807269279427262860163364731880429500190673239996578394383347892769342551169039890430387441770541524650042637843529108753855209217596157514758630843630059137 : Int) * 1099511627776 ≤ (1410588854066 : Int) * 2968969851436539984845988881069355250683559467238171986183145232326137313258865539922849100694802028011903027024357374293554764470589437462213274632192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644489198327736615823013280560681036617339225469536508758293462649882655619141787297774904061807621677645505592578360634531359514991983326530058535729375233557513988210688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) / q11EdgeS002G021082P02LogDown)) + ((q11EdgeS002G021082P02LogK : Rat) * L2.hi))) = N3.frac (1410588854066) 1099511627776 := root129_rup_cert (1410588854066 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082P02LogPositive.lo = N3.frac (88161803379) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G021082P02LogPositive.hi = N3.frac (705294427033) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410588854064 : Int) * 68719476736 = (88161803379 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogK : Rat) * L2.lo))) = q11EdgeS002G021082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410588854066 : Int) * 549755813888 = (705294427033 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082P02LogY * q11EdgeS002G021082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P02LogY) * q11EdgeS002G021082P02LogP6) / ((1 : Rat) - (q11EdgeS002G021082P02LogY ^ 2))))) + ((q11EdgeS002G021082P02LogUp - q11EdgeS002G021082P02LogDown) / q11EdgeS002G021082P02LogDown)) + ((q11EdgeS002G021082P02LogK : Rat) * L2.hi))) = q11EdgeS002G021082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082P02LogValue : QI := ⟨((88161803379 : Rat) / 68719476736), ((705294427033 : Rat) / 549755813888)⟩
theorem q11EdgeS002G021082P02LogValue_exact : logI q11EdgeS002G021082P02LogArgument = q11EdgeS002G021082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P02LogArgument q11EdgeS002G021082P02LogK q11EdgeS002G021082P02LogPositive q11EdgeS002G021082P02LogValue q11EdgeS002G021082P02LogK_exact q11EdgeS002G021082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02LogArgument = N3.frac (91280051906022147258074686922215481287159241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (91280051906022147258074686922215481287159241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91280051906022147258074686922215481287159240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P02LogPositive.lo = N3.frac (88161803379) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G021082P02LogPositive.hi = N3.frac (705294427033) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G021082P02LogValue.lo = N3.frac (88161803379) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G021082P02LogValue.hi = N3.frac (705294427033) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88161803379 : Int) * 68719476736 = (88161803379 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G021082P02LogPositive.lo = q11EdgeS002G021082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (705294427033 : Int) * 549755813888 = (705294427033 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G021082P02LogPositive.hi = q11EdgeS002G021082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P02AtanMagnitude : Rat := ((9512217275973931171421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082P02AtanReduced : Rat := ((893182176650000000000 : Rat) / 9512217275973931171421)
def q11EdgeS002G021082P02AtanRatio : Rat := ((893182176650000000000 : Rat) / 9512217275973931171421)
def q11EdgeS002G021082P02AtanDown : Rat := ((25810601263 : Rat) / 274877906944)
def q11EdgeS002G021082P02AtanUp : Rat := ((103242405053 : Rat) / 1099511627776)
def q11EdgeS002G021082P02AtanIndex : Nat := 0
theorem q11EdgeS002G021082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P02AtanArgument = q11EdgeS002G021082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P02AtanArgument = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (9512217275973931171421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9512217275973931171421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P02AtanMagnitude = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9512217275973931171421 : Int) * 893182176650000000000 = (9512217275973931171421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P02AtanArgument = q11EdgeS002G021082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P02AtanMagnitude = q11EdgeS002G021082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P02AtanMagnitude = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (9512217275973931171421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8619035099323931171420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (9512217275973931171421 : Int) = (893182176650000000000 : Int) * 1 * (9512217275973931171421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P02AtanMagnitude) = N3.frac (893182176650000000000) (9512217275973931171421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P02AtanReduced = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hInt14 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 9512217275973931171421 = (893182176650000000000 : Int) * 9512217275973931171421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P02AtanMagnitude) = q11EdgeS002G021082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P02AtanIndex_exact : atIdx q11EdgeS002G021082P02AtanReduced = q11EdgeS002G021082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P02AtanReduced = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9512217275973931171421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9512217275973931171420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 9512217275973931171421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366759862773931171420 rfl
  have hBridge13 : q11EdgeS002G021082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082P02AtanIndex]
theorem q11EdgeS002G021082P02AtanRatio_exact : (q11EdgeS002G021082P02AtanReduced - (q11EdgeS002G021082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P02AtanReduced * ((q11EdgeS002G021082P02AtanIndex : Rat) / 4)) = q11EdgeS002G021082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P02AtanReduced = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 9512217275973931171421) * (9512217275973931171421 : Int) = (893182176650000000000 : Int) * 9512217275973931171421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082P02AtanReduced - ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (9512217275973931171421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9512217275973931171421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082P02AtanReduced * ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P02AtanReduced * ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (9512217275973931171421 : Int) = (893182176650000000000 : Int) * 9512217275973931171421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P02AtanReduced - ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P02AtanReduced * ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (9512217275973931171421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P02AtanRatio = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hInt35 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9512217275973931171421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 9512217275973931171421 = (893182176650000000000 : Int) * 9512217275973931171421 := rfl
  have hBridge38 : ((q11EdgeS002G021082P02AtanReduced - ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P02AtanReduced * ((q11EdgeS002G021082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P02AtanDown_exact : rdn q11EdgeS002G021082P02AtanRatio = q11EdgeS002G021082P02AtanDown := by
  have hBridge1 : q11EdgeS002G021082P02AtanRatio = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hInt2 : 0 < (9512217275973931171421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103242405052 : Int) * 9512217275973931171421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219608837784271581108 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((103242405052 : Int)+1) * 9512217275973931171421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9292608438189659590312 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P02AtanRatio) = N3.frac (103242405052) 1099511627776 := root129_rdn_cert (103242405052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103242405052 : Int) * 274877906944 = (25810601263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P02AtanRatio) = q11EdgeS002G021082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P02AtanUp_exact : rup q11EdgeS002G021082P02AtanRatio = q11EdgeS002G021082P02AtanUp := by
  have hBridge1 : q11EdgeS002G021082P02AtanRatio = N3.frac (893182176650000000000) (9512217275973931171421) := rfl
  have hInt2 : 0 < (9512217275973931171421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103242405053 : Int)-1) * 9512217275973931171421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219608837784271581107 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (103242405053 : Int) * 9512217275973931171421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9292608438189659590313 rfl
  have hBridge5 : (rup q11EdgeS002G021082P02AtanRatio) = N3.frac (103242405053) 1099511627776 := root129_rup_cert (103242405053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P02AtanUp = N3.frac (103242405053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103242405053 : Int) * 1099511627776 = (103242405053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P02AtanRatio) = q11EdgeS002G021082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P02AtanH0 : Rat := ((8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G021082P02AtanH1 : Rat := ((37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G021082P02AtanH2 : Rat := ((297062093881922253959520021786222629300731625016170890296553918338633253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G021082P02AtanH3 : Rat := ((561342198920025692338970383408088355415610535679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G021082P02AtanH4 : Rat := ((825140816747039362853975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G021082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P02AtanP1 : Rat := ((666187137557577195169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G021082P02AtanP2 : Rat := ((443805302247158279923145010878529116938561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G021082P02AtanP3 : Rat := ((295657383936909756515945361353342927235344415076758250479011809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G021082P02AtanP4 : Rat := ((196963146302691514187271032020045506281966540398612612647929536770067788165048750721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G021082P02AtanP5 : Rat := ((131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G021082P02AtanP6 : Rat := ((87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G021082P02AtanH6_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 6 0 = q11EdgeS002G021082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P02AtanH5_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 5 1 = q11EdgeS002G021082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-666187137557577195169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH6)) = q11EdgeS002G021082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 5 0 q11EdgeS002G021082P02AtanH6 q11EdgeS002G021082P02AtanH5 q11EdgeS002G021082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8406a2b59913c727 : q11EdgeS002G021082P02AtanH4 = N3.frac (825140816747039362853975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanH4_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 4 2 = q11EdgeS002G021082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH4 = N3.frac (825140816747039362853975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8406a2b59913c727
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-666187137557577195169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-666187137557577195169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH5) = N3.frac (-666187137557577195169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-666187137557577195169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825140816747039362853975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH5)) = N3.frac (825140816747039362853975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825140816747039362853975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825140816747039362853975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH5)) = q11EdgeS002G021082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 4 1 q11EdgeS002G021082P02AtanH5 q11EdgeS002G021082P02AtanH4 q11EdgeS002G021082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_57e02b19e1699e34 : q11EdgeS002G021082P02AtanH3 = N3.frac (561342198920025692338970383408088355415610535679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanH3_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 3 3 = q11EdgeS002G021082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH3 = N3.frac (561342198920025692338970383408088355415610535679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57e02b19e1699e34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH4 = N3.frac (825140816747039362853975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8406a2b59913c727
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-666187137557577195169 : Int) * (825140816747039362853975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-549698198790631508587265784844531227422446775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH4) = N3.frac (-549698198790631508587265784844531227422446775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-549698198790631508587265784844531227422446775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561342198920025692338970383408088355415610535679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH4)) = N3.frac (561342198920025692338970383408088355415610535679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561342198920025692338970383408088355415610535679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561342198920025692338970383408088355415610535679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH4)) = q11EdgeS002G021082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 3 2 q11EdgeS002G021082P02AtanH4 q11EdgeS002G021082P02AtanH3 q11EdgeS002G021082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09ba9634a4fec2ae : q11EdgeS002G021082P02AtanH2 = N3.frac (297062093881922253959520021786222629300731625016170890296553918338633253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanH2_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 2 4 = q11EdgeS002G021082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH2 = N3.frac (297062093881922253959520021786222629300731625016170890296553918338633253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_09ba9634a4fec2ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH3 = N3.frac (561342198920025692338970383408088355415610535679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57e02b19e1699e34
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-666187137557577195169 : Int) * (561342198920025692338970383408088355415610535679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-373958952688808016749568299730207121711406468191795474784582420934751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH3) = N3.frac (-373958952688808016749568299730207121711406468191795474784582420934751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-373958952688808016749568299730207121711406468191795474784582420934751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297062093881922253959520021786222629300731625016170890296553918338633253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH3)) = N3.frac (297062093881922253959520021786222629300731625016170890296553918338633253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297062093881922253959520021786222629300731625016170890296553918338633253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297062093881922253959520021786222629300731625016170890296553918338633253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH3)) = q11EdgeS002G021082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 2 3 q11EdgeS002G021082P02AtanH3 q11EdgeS002G021082P02AtanH2 q11EdgeS002G021082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_327aed1338a62827 : q11EdgeS002G021082P02AtanH1 = N3.frac (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanH1_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 1 5 = q11EdgeS002G021082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH1 = N3.frac (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_327aed1338a62827
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH2 = N3.frac (297062093881922253959520021786222629300731625016170890296553918338633253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_09ba9634a4fec2ae
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-666187137557577195169 : Int) * (297062093881922253959520021786222629300731625016170890296553918338633253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-197898946000058051519591922644812957671526500247778839385534375104084015722698462540694354757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH2) = N3.frac (-197898946000058051519591922644812957671526500247778839385534375104084015722698462540694354757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-197898946000058051519591922644812957671526500247778839385534375104084015722698462540694354757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH2)) = N3.frac (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH2)) = q11EdgeS002G021082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 1 4 q11EdgeS002G021082P02AtanH2 q11EdgeS002G021082P02AtanH1 q11EdgeS002G021082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0e7d7f2e2e38217 : q11EdgeS002G021082P02AtanH0 = N3.frac (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanH0_exact : hsum (-q11EdgeS002G021082P02AtanDown ^ 2) 0 6 = q11EdgeS002G021082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge8 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (-666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P02AtanH0 = N3.frac (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e0e7d7f2e2e38217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P02AtanH1 = N3.frac (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_327aed1338a62827
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-666187137557577195169 : Int) * (37446525896661244822721284399160495458559609414698723072370341128964882403903763867728489153723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24946393898572441425588464632836452070160394815868417531378121132276583789310286109634671716224416358617908813964187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH1) = N3.frac (-24946393898572441425588464632836452070160394815868417531378121132276583789310286109634671716224416358617908813964187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24946393898572441425588464632836452070160394815868417531378121132276583789310286109634671716224416358617908813964187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH1)) = N3.frac (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P02AtanDown ^ 2)) * q11EdgeS002G021082P02AtanH1)) = q11EdgeS002G021082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P02AtanDown ^ 2) 0 5 q11EdgeS002G021082P02AtanH1 q11EdgeS002G021082P02AtanH0 q11EdgeS002G021082P02AtanH1_exact hBridge33
theorem q11EdgeS002G021082P02AtanP0_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9af34f5589941bfd : q11EdgeS002G021082P02AtanP1 = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP1_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP1 = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9af34f5589941bfd
  have hBridge2 : q11EdgeS002G021082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP0 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (666187137557577195169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (666187137557577195169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP0 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 0 q11EdgeS002G021082P02AtanP0 q11EdgeS002G021082P02AtanP1 q11EdgeS002G021082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd0a78622fa3c7a4 : q11EdgeS002G021082P02AtanP2 = N3.frac (443805302247158279923145010878529116938561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP2_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP2 = N3.frac (443805302247158279923145010878529116938561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd0a78622fa3c7a4
  have hBridge2 : q11EdgeS002G021082P02AtanP1 = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9af34f5589941bfd
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (666187137557577195169 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (443805302247158279923145010878529116938561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP1 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (443805302247158279923145010878529116938561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443805302247158279923145010878529116938561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (443805302247158279923145010878529116938561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP1 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 1 q11EdgeS002G021082P02AtanP1 q11EdgeS002G021082P02AtanP2 q11EdgeS002G021082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c6b59e0dfee468d3 : q11EdgeS002G021082P02AtanP3 = N3.frac (295657383936909756515945361353342927235344415076758250479011809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP3_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP3 = N3.frac (295657383936909756515945361353342927235344415076758250479011809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6b59e0dfee468d3
  have hBridge2 : q11EdgeS002G021082P02AtanP2 = N3.frac (443805302247158279923145010878529116938561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bd0a78622fa3c7a4
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443805302247158279923145010878529116938561 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (295657383936909756515945361353342927235344415076758250479011809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP2 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (295657383936909756515945361353342927235344415076758250479011809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295657383936909756515945361353342927235344415076758250479011809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (295657383936909756515945361353342927235344415076758250479011809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP2 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 2 q11EdgeS002G021082P02AtanP2 q11EdgeS002G021082P02AtanP3 q11EdgeS002G021082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c0b0d43916b7ce9 : q11EdgeS002G021082P02AtanP4 = N3.frac (196963146302691514187271032020045506281966540398612612647929536770067788165048750721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP4_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP4 = N3.frac (196963146302691514187271032020045506281966540398612612647929536770067788165048750721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c0b0d43916b7ce9
  have hBridge2 : q11EdgeS002G021082P02AtanP3 = N3.frac (295657383936909756515945361353342927235344415076758250479011809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c6b59e0dfee468d3
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295657383936909756515945361353342927235344415076758250479011809 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (196963146302691514187271032020045506281966540398612612647929536770067788165048750721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP3 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (196963146302691514187271032020045506281966540398612612647929536770067788165048750721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196963146302691514187271032020045506281966540398612612647929536770067788165048750721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (196963146302691514187271032020045506281966540398612612647929536770067788165048750721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP3 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 3 q11EdgeS002G021082P02AtanP3 q11EdgeS002G021082P02AtanP4 q11EdgeS002G021082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e4738e16b913747e : q11EdgeS002G021082P02AtanP5 = N3.frac (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP5_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP5 = N3.frac (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e4738e16b913747e
  have hBridge2 : q11EdgeS002G021082P02AtanP4 = N3.frac (196963146302691514187271032020045506281966540398612612647929536770067788165048750721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1c0b0d43916b7ce9
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196963146302691514187271032020045506281966540398612612647929536770067788165048750721 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP4 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP4 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 4 q11EdgeS002G021082P02AtanP4 q11EdgeS002G021082P02AtanP5 q11EdgeS002G021082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c12ca177bc1e30c8 : q11EdgeS002G021082P02AtanP6 = N3.frac (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanP6_exact : (q11EdgeS002G021082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P02AtanP6 = N3.frac (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c12ca177bc1e30c8
  have hBridge2 : q11EdgeS002G021082P02AtanP5 = N3.frac (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e4738e16b913747e
  have hBridge3 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25810601263 : Int) * (25810601263 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (666187137557577195169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P02AtanDown ^ 2) = (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanDown) := pow_two q11EdgeS002G021082P02AtanDown
  have hBridge10 : (q11EdgeS002G021082P02AtanDown ^ 2) = N3.frac (666187137557577195169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131214314639724353897729097820465595075839765854388048432979114857807292301000159707313211442162646466849 : Int) * (666187137557577195169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P02AtanP5 * (q11EdgeS002G021082P02AtanDown ^ 2)) = N3.frac (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P02AtanP5 * (q11EdgeS002G021082P02AtanDown ^ 2)) = q11EdgeS002G021082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P02AtanDown ^ 2) 5 q11EdgeS002G021082P02AtanP5 q11EdgeS002G021082P02AtanP6 q11EdgeS002G021082P02AtanP5_exact hBridge19
def q11EdgeS002G021082P02AtanSeries : QI := ⟨((215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Rat) / (45045 * 2 ^ 494)), ((215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G021082P02AtanShifted : QI := ⟨((215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Rat) / (45045 * 2 ^ 494)), ((215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G021082P02AtanPositive : QI := ⟨((64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Rat) / (859165191650390625 * 2 ^ 494)), ((64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G021082P02AtanValue : QI := ⟨((1624168252441 : Rat) / 1099511627776), ((1624168252443 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a674d6830af15596 : q11EdgeS002G021082P02AtanSeries.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84c65948648d2b2b : q11EdgeS002G021082P02AtanSeries.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanSeries_exact : atser q11EdgeS002G021082P02AtanRatio = q11EdgeS002G021082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P02AtanRatio q11EdgeS002G021082P02AtanDown q11EdgeS002G021082P02AtanUp q11EdgeS002G021082P02AtanH0 q11EdgeS002G021082P02AtanP6 q11EdgeS002G021082P02AtanSeries
    q11EdgeS002G021082P02AtanDown_exact q11EdgeS002G021082P02AtanUp_exact q11EdgeS002G021082P02AtanH0_exact q11EdgeS002G021082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02AtanDown = N3.frac (25810601263) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G021082P02AtanUp = N3.frac (103242405053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P02AtanH0 = N3.frac (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e0e7d7f2e2e38217
  have hBridge7 : q11EdgeS002G021082P02AtanP6 = N3.frac (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c12ca177bc1e30c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25810601263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25810601263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25810601263 : Int) * (8508050573008106962983591157054514912592420640944304876496174169224687537350554386924767364107290127103567465336855653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (219597900865350919288023372166546893962810266799384344957949212026858695882320578732910591214008803422126768952629155237770489739 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) = N3.frac (219597900865350919288023372166546893962810266799384344957949212026858695882320578732910591214008803422126768952629155237770489739) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25810601263 : Int) * (87413288676417263315143098472205437831907029113336367354947079824093022696897922934663943435954722950992186605800813161452481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) = N3.frac (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat)) = N3.frac (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((219597900865350919288023372166546893962810266799384344957949212026858695882320578732910591214008803422126768952629155237770489739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) - ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat))) = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((219597900865350919288023372166546893962810266799384344957949212026858695882320578732910591214008803422126768952629155237770489739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2256189539114519014836836024452439044099687547331257413395429067805897189450041195879513844928613531809694018710814151311412429013083503 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215700527485061179583242151866246998374444462378097118424730376447894849618598155375699081124922774032165598895652411168472959570707929959102978229529447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) + ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat))) = N3.frac (215700527485061179583242151866246998374444462378097118424730376447894849618598155375699081124922774032165598895652411168472959570707929959102978229529447) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((103242405053 : Int) * 274877906944 - (25810601263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G021082P02AtanUp - q11EdgeS002G021082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((215700527485061179583242151866246998374444462378097118424730376447894849618598155375699081124922774032165598895652411168472959570707929959102978229529447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) + ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P02AtanUp - q11EdgeS002G021082P02AtanDown)) = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082P02AtanSeries.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a674d6830af15596
  have hBridge52 : q11EdgeS002G021082P02AtanSeries.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84c65948648d2b2b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) - ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat))) = q11EdgeS002G021082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanH0) + ((q11EdgeS002G021082P02AtanDown * q11EdgeS002G021082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P02AtanUp - q11EdgeS002G021082P02AtanDown)) = q11EdgeS002G021082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1f4cf07c23e8425 : q11EdgeS002G021082P02AtanShifted.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3bd34a0e223808 : q11EdgeS002G021082P02AtanShifted.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanShifted_exact : atanS q11EdgeS002G021082P02AtanReduced = q11EdgeS002G021082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P02AtanReduced q11EdgeS002G021082P02AtanRatio q11EdgeS002G021082P02AtanIndex q11EdgeS002G021082P02AtanSeries q11EdgeS002G021082P02AtanShifted
    q11EdgeS002G021082P02AtanIndex_exact q11EdgeS002G021082P02AtanRatio_exact q11EdgeS002G021082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02AtanSeries.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a674d6830af15596
  have hBridge5 : q11EdgeS002G021082P02AtanSeries.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_84c65948648d2b2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082P02AtanSeries.lo) = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082P02AtanSeries.hi) = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082P02AtanShifted.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1f4cf07c23e8425
  have hBridge17 : q11EdgeS002G021082P02AtanShifted.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de3bd34a0e223808
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082P02AtanSeries.lo) = q11EdgeS002G021082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082P02AtanSeries.hi) = q11EdgeS002G021082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd42b7259bb85981 : q11EdgeS002G021082P02AtanPositive.lo = N3.frac (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afaf292541f363ae : q11EdgeS002G021082P02AtanPositive.hi = N3.frac (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G021082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P02AtanPositive_exact : atanP q11EdgeS002G021082P02AtanMagnitude = q11EdgeS002G021082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P02AtanMagnitude q11EdgeS002G021082P02AtanReduced q11EdgeS002G021082P02AtanShifted q11EdgeS002G021082P02AtanPositive
    q11EdgeS002G021082P02AtanReduced_exact q11EdgeS002G021082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02AtanMagnitude = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (9512217275973931171421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8619035099323931171420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P02AtanShifted.lo = N3.frac (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e1f4cf07c23e8425
  have hBridge24 : q11EdgeS002G021082P02AtanShifted.hi = N3.frac (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de3bd34a0e223808
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (215700527487156568404739471058873832993728632890094544030628631937519152084012036766615433730121383688447293603536222226761232209748958191446078849018727 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P02AtanShifted.hi) = N3.frac (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (215700527485045544189736088249474179100795006975521507590027370834020019295158260508176192339435329001220243603876969988923293628639341870969917560853657 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P02AtanShifted.lo) = N3.frac (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P02AtanPositive.lo = N3.frac (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd42b7259bb85981
  have hBridge46 : q11EdgeS002G021082P02AtanPositive.hi = N3.frac (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afaf292541f363ae
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P02AtanShifted.hi) = q11EdgeS002G021082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P02AtanShifted.lo) = q11EdgeS002G021082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P02AtanValue_exact : atanI q11EdgeS002G021082P02AtanArgument = q11EdgeS002G021082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P02AtanArgument q11EdgeS002G021082P02AtanMagnitude q11EdgeS002G021082P02AtanPositive q11EdgeS002G021082P02AtanValue
    q11EdgeS002G021082P02AtanMagnitude_exact q11EdgeS002G021082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02AtanArgument = N3.frac (9512217275973931171421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (9512217275973931171421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9512217275973931171421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P02AtanPositive.lo = N3.frac (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cd42b7259bb85981
  have hBridge10 : q11EdgeS002G021082P02AtanPositive.hi = N3.frac (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afaf292541f363ae
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1624168252441 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33316842471515041579482943195652264592015989265121174307852953371485175719831293018258659288150308679241177634230888958989620196629167248399464344731384978296052645888 rfl
  have hInt13 : (64912109382577821291037309208776372449903397451148395169054743892766519131800605706281266128501625346781653603718344188210240987888988146131780348255917702148809789813 : Int) * 1099511627776 < ((1624168252441 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10626646106292417815074571559358102983748261777486208657912898267991346147398813968716087090754377521038323650882786456112084198518814255232360960868615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P02AtanPositive.lo) = N3.frac (1624168252441) 1099511627776 := root129_rdn_cert (1624168252441 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1624168252443 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33644740680717208121612172589502073973911398922235163954774978875934529824963649934749491931537617192186943800099293277203962322956349183252821142826226466087675887615 rfl
  have hInt17 : (64912109382618085882760234484181119698142161471353139016680140715291780106475431368333767325154022957507448546849044152678701226650784251487855301051456460680152510091 : Int) * 1099511627776 ≤ (1624168252443 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10298747897090251272945342165508293601852852120372219010990872763541992042266457052225254447367069008092557485014382137897742072191632320379004162773773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G021082P02AtanPositive.hi) = N3.frac (1624168252443) 1099511627776 := root129_rup_cert (1624168252443 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P02AtanValue.lo = N3.frac (1624168252441) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G021082P02AtanValue.hi = N3.frac (1624168252443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624168252441 : Int) * 1099511627776 = (1624168252441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P02AtanPositive.lo) = q11EdgeS002G021082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624168252443 : Int) * 1099511627776 = (1624168252443 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P02AtanPositive.hi) = q11EdgeS002G021082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P02 : EV := ⟨⟨((-114264761873 : Rat) / 274877906944), ((-7141547617 : Rat) / 17179869184)⟩, ⟨((88161803379 : Rat) / 137438953472), ((705294427033 : Rat) / 1099511627776)⟩, ⟨((1624168252441 : Rat) / 1099511627776), ((1624168252443 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G021082P02AtU_exact : edge q11EdgeS002G021082P02U q11EdgeS002G021082Y = q11EdgeS002G021082P02 := by
  refine q11Edge082_exact q11EdgeS002G021082P02U q11EdgeS002G021082Y q11EdgeS002G021082P02LogArgument q11EdgeS002G021082P02AtanArgument q11EdgeS002G021082P02LogValue q11EdgeS002G021082P02AtanValue q11EdgeS002G021082P02
    q11EdgeS002G021082P02LogArgument_exact q11EdgeS002G021082P02AtanArgument_exact q11EdgeS002G021082P02LogValue_exact q11EdgeS002G021082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P02U = N3.frac (9512217275973931171421) (5030425598317546645000) := rfl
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
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (9512217275973931171421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9512217275973931171421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P02LogValue.lo = N3.frac (88161803379) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G021082P02LogValue.hi = N3.frac (705294427033) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (88161803379 : Int) * (137438953472 : Int) = (88161803379 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) = N3.frac (88161803379) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (705294427033 : Int) * (1099511627776 : Int) = (705294427033 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) = N3.frac (705294427033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P02AtanValue.lo = N3.frac (1624168252441) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G021082P02AtanValue.hi = N3.frac (1624168252443) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((88161803379 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-49277150093 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) - (1 : Rat)) = N3.frac (-49277150093) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691376429751523054823344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9512217275973931171421 : Int) * (-49277150093 : Int) * (691376429751523054823344701440000 : Int) = (-468734958425395009089363929092153 : Int) * 5030425598317546645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) - (1 : Rat))) = N3.frac (-468734958425395009089363929092153) (691376429751523054823344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (1624168252441 : Int) * (8642205371894038185291808768 : Int) = (2266684585876686024535390625 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.lo) = N3.frac (2266684585876686024535390625) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691376429751523054823344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691376429751523054823344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-468734958425395009089363929092153 : Int) * 8642205371894038185291808768 + (2266684585876686024535390625 : Int) * 691376429751523054823344701440000) * (691376429751523054823344701440000 : Int) = (-287400191555260127126532679092153 : Int) * 691376429751523054823344701440000 * 8642205371894038185291808768 := rfl
  have hBridge57 : ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.lo)) = N3.frac (-287400191555260127126532679092153) (691376429751523054823344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((705294427033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394217200743 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) - (1 : Rat)) = N3.frac (-394217200743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9512217275973931171421 : Int) * (-394217200743 : Int) * (5531011438012184438586757611520000 : Int) = (-3749879667393647855438937501565803 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3749879667393647855438937501565803) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (1624168252443 : Int) * (8642205371894038185291808768 : Int) = (2266684585879477218837421875 : Int) * 1006085119663509329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.hi) = N3.frac (2266684585879477218837421875) (8642205371894038185291808768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8642205371894038185291808768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3749879667393647855438937501565803 : Int) * 8642205371894038185291808768 + (2266684585879477218837421875 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-2299201532430782435382987501565803 : Int) * 5531011438012184438586757611520000 * 8642205371894038185291808768 := rfl
  have hBridge77 : ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.hi)) = N3.frac (-2299201532430782435382987501565803) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691376429751523054823344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-457059047492 : Int) * 691376429751523054823344701440000 ≤ (-287400191555260127126532679092153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592506241833386058280133850038272 rfl
  have hInt80 : (-287400191555260127126532679092153 : Int) * 1099511627776 < ((-457059047492 : Int)+1) * 691376429751523054823344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98870187918136996543210851401727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.lo))) = N3.frac (-457059047492) 1099511627776 := root129_rdn_cert (-457059047492 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-457059047488 : Int)-1) * 5531011438012184438586757611520000 < (-2299201532430782435382987501565803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569937499393525385772488166735871 rfl
  have hInt84 : (-2299201532430782435382987501565803 : Int) * 1099511627776 ≤ (-457059047488 : Int) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4961073938618659052814269444784128 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.hi))) = N3.frac (-457059047488) 1099511627776 := root129_rup_cert (-457059047488 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P02.g.lo = N3.frac (-114264761873) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-457059047492 : Int) * 274877906944 = (-114264761873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.lo))) = q11EdgeS002G021082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P02.g.hi = N3.frac (-7141547617) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-457059047488 : Int) * 17179869184 = (-7141547617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P02AtanValue.hi))) = q11EdgeS002G021082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P02.l.lo = N3.frac (88161803379) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (88161803379 : Int) * 137438953472 = (88161803379 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.lo) = q11EdgeS002G021082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P02.l.hi = N3.frac (705294427033) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (705294427033 : Int) * 1099511627776 = (705294427033 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P02LogValue.hi) = q11EdgeS002G021082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P02.a.lo = N3.frac (1624168252441) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624168252441 : Int) * 1099511627776 = (1624168252441 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G021082P02AtanValue.lo = q11EdgeS002G021082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P02.a.hi = N3.frac (1624168252443) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624168252443 : Int) * 1099511627776 = (1624168252443 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G021082P02AtanValue.hi = q11EdgeS002G021082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P02_exact : edge (q11EdgeS002G021082X - pinnedEdge 2) q11EdgeS002G021082Y = q11EdgeS002G021082P02 := by
  rw [q11EdgeS002G021082P02U_exact]
  exact q11EdgeS002G021082P02AtU_exact

end Li2Lean.P0.Q11Data
end
