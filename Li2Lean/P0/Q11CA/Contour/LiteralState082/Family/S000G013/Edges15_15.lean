/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082E2U : Rat := ((5077118177235832081 : Rat) / 12501340258005845000)
def q11EdgeS000G013082E2LogArgument : Rat := ((25864984573224145075635289444428790561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082E2AtanArgument : Rat := ((5077118177235832081 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082E2U_exact : q11EdgeS000G013082X - 2 = q11EdgeS000G013082E2U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 1 - (2 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (5077118177235832081 : Int) * 12501340258005845000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082X - (2 : Rat)) = N3.frac (5077118177235832081) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082E2U = N3.frac (5077118177235832081) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077118177235832081 : Int) * 12501340258005845000 = (5077118177235832081 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X - (2 : Rat)) = q11EdgeS000G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082E2LogArgument_exact : q11EdgeS000G013082E2U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082E2LogArgument := by
  have hBridge1 : q11EdgeS000G013082E2U = N3.frac (5077118177235832081) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077118177235832081 : Int) * (5077118177235832081 : Int) * (156283508246437647231616054164025000000 : Int) = (25777128985618498019385289444428790561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082E2U * q11EdgeS000G013082E2U) = N3.frac (25777128985618498019385289444428790561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2U ^ 2) = (q11EdgeS000G013082E2U * q11EdgeS000G013082E2U) := pow_two q11EdgeS000G013082E2U
  have hBridge8 : (q11EdgeS000G013082E2U ^ 2) = N3.frac (25777128985618498019385289444428790561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25777128985618498019385289444428790561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082E2U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082E2LogArgument = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 = (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082E2U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082E2AtanArgument_exact : q11EdgeS000G013082E2U / q11EdgeS000G013082Y = q11EdgeS000G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G013082E2U = N3.frac (5077118177235832081) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077118177235832081 : Int) * 2500268051601169 * (296404432500000000 : Int) = (5077118177235832081 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082E2U / q11EdgeS000G013082Y) = N3.frac (5077118177235832081) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082E2AtanArgument = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077118177235832081 : Int) * 296404432500000000 = (5077118177235832081 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082E2U / q11EdgeS000G013082Y) = q11EdgeS000G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082E2LogK : Int := -3
def q11EdgeS000G013082E2LogDown : Rat := ((1455756994943 : Rat) / 1099511627776)
def q11EdgeS000G013082E2LogUp : Rat := ((11373101523 : Rat) / 8589934592)
def q11EdgeS000G013082E2LogY : Rat := ((356245367167 : Rat) / 2555268622719)
theorem q11EdgeS000G013082E2LogK_exact : logRed q11EdgeS000G013082E2LogArgument = q11EdgeS000G013082E2LogK := by
  have hBridge1 : q11EdgeS000G013082E2LogArgument = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7102510968306740057755642805142932959 : Int) * 25864984573224145075635289444428790561 + (1175468471930700658232074178551252667 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082E2LogArgument.num = (25864984573224145075635289444428790561 : Int) ∧ q11EdgeS000G013082E2LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (-7102510968306740057755642805142932959) (1175468471930700658232074178551252667) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 25864984573224145075635289444428790561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25864984573224145075635289444428790561 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25864984573224145075635289444428790561 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25864984573224145075635289444428790561 : Int) * 4 * (39070877061609411807904013541006250000 : Int) = (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G013082E2LogArgument / pow2z (-2 : Int)) = N3.frac (25864984573224145075635289444428790561) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (25864984573224145075635289444428790561 : Int) * 3 ≤ (4 : Int) * 39070877061609411807904013541006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78688554526765212004710185830738628317 rfl
  have hBridge43 : (q11EdgeS000G013082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt45 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt46 : (25864984573224145075635289444428790561 : Int) * 3 < (2 : Int) * 39070877061609411807904013541006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546800403546388388902158748726128316 rfl
  have hBridge47 : (q11EdgeS000G013082E2LogArgument / pow2z (-2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge39] using N3.lt hInt44 hInt45 hInt46
  have hInt48 : (124 : Int) - 126 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25864984573224145075635289444428790561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_lower q11EdgeS000G013082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G013082E2LogDown_exact : rdn (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK) = q11EdgeS000G013082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G013082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G013082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G013082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G013082E2LogArgument = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := rfl
  have hInt11 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19535438530804705903952006770503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25864984573224145075635289444428790561 : Int) * 8 * (19535438530804705903952006770503125000 : Int) = (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK) = N3.frac (25864984573224145075635289444428790561) (19535438530804705903952006770503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (19535438530804705903952006770503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1455756994943 : Int) * 19535438530804705903952006770503125000 ≤ (25864984573224145075635289444428790561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8854814277667970430790702053397347336 rfl
  have hInt19 : (25864984573224145075635289444428790561 : Int) * 1099511627776 < ((1455756994943 : Int)+1) * 19535438530804705903952006770503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10680624253136735473161304717105777663 rfl
  have hBridge20 : (rdn (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK)) = N3.frac (1455756994943) 1099511627776 := root129_rdn_cert (1455756994943 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G013082E2LogDown = N3.frac (1455756994943) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1455756994943 : Int) * 1099511627776 = (1455756994943 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK)) = q11EdgeS000G013082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G013082E2LogUp_exact : rup (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK) = q11EdgeS000G013082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G013082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G013082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G013082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G013082E2LogArgument = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := rfl
  have hInt18 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19535438530804705903952006770503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25864984573224145075635289444428790561 : Int) * 8 * (19535438530804705903952006770503125000 : Int) = (25864984573224145075635289444428790561 : Int) * 156283508246437647231616054164025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK) = N3.frac (25864984573224145075635289444428790561) (19535438530804705903952006770503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (19535438530804705903952006770503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1455756994944 : Int)-1) * 19535438530804705903952006770503125000 < (25864984573224145075635289444428790561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8854814277667970430790702053397347335 rfl
  have hInt26 : (25864984573224145075635289444428790561 : Int) * 1099511627776 ≤ (1455756994944 : Int) * 19535438530804705903952006770503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10680624253136735473161304717105777664 rfl
  have hBridge27 : (rup (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK)) = N3.frac (1455756994944) 1099511627776 := root129_rup_cert (1455756994944 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G013082E2LogUp = N3.frac (11373101523) (8589934592) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1455756994944 : Int) * 8589934592 = (11373101523 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G013082E2LogArgument / pow2z q11EdgeS000G013082E2LogK)) = q11EdgeS000G013082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G013082E2LogY_exact : logCoordinate q11EdgeS000G013082E2LogDown = q11EdgeS000G013082E2LogY := by
  have hBridge1 : q11EdgeS000G013082E2LogDown = N3.frac (1455756994943) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1455756994943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (356245367167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082E2LogDown - (1 : Rat)) = N3.frac (356245367167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1455756994943 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2555268622719 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082E2LogDown + (1 : Rat)) = N3.frac (2555268622719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356245367167 : Int) * 1099511627776 * (2555268622719 : Int) = (356245367167 : Int) * 1099511627776 * (2555268622719 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082E2LogDown - (1 : Rat)) / (q11EdgeS000G013082E2LogDown + (1 : Rat))) = N3.frac (356245367167) (2555268622719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082E2LogDown = ((q11EdgeS000G013082E2LogDown - (1 : Rat)) / (q11EdgeS000G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082E2LogDown = N3.frac (356245367167) (2555268622719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt23 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356245367167 : Int) * 2555268622719 = (356245367167 : Int) * 2555268622719 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082E2LogDown = q11EdgeS000G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082E2LogH0 : Rat := ((511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588 : Rat) / 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265)
def q11EdgeS000G013082E2LogH1 : Rat := ((26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907 : Rat) / 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865)
def q11EdgeS000G013082E2LogH2 : Rat := ((2415165764982472560700778883038684748853217868483652289084360180431717513568 : Rat) / 11907966183146207137014846223220331592633396210066186433513160672991563297465)
def q11EdgeS000G013082E2LogH3 : Rat := ((52907299463936348278206216331173966154282840982335 : Rat) / 364749297494278135197847646431524701544318599711013)
def q11EdgeS000G013082E2LogH4 : Rat := ((900809530017609414406612 : Rat) / 7980375008530534088053619)
def q11EdgeS000G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082E2LogP1 : Rat := ((126910761627950641605889 : Rat) / 6529397734252255162952961)
def q11EdgeS000G013082E2LogP2 : Rat := ((16106341416986508987605278436305653216799480321 : Rat) / 42633034772058483334813361271217172907777498667521)
def q11EdgeS000G013082E2LogP3 : Rat := ((2044068056269563609070507155883975071398907187850375838912256093210369 : Rat) / 278368040644976270735411989633722037230391080235313449095112846901101479681)
def q11EdgeS000G013082E2LogP4 : Rat := ((259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041 : Rat) / 1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441)
def q11EdgeS000G013082E2LogP5 : Rat := ((32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449 : Rat) / 11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801)
def q11EdgeS000G013082E2LogP6 : Rat := ((4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161 : Rat) / 77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761)
theorem q11EdgeS000G013082E2LogH6_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 6 0 = q11EdgeS000G013082E2LogH6 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082E2LogH5_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 5 1 = q11EdgeS000G013082E2LogH5 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6529397734252255162952961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH6)) = q11EdgeS000G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 5 0 q11EdgeS000G013082E2LogH6 q11EdgeS000G013082E2LogH5 q11EdgeS000G013082E2LogH6_exact hBridge32
theorem q11EdgeS000G013082E2LogH4_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 4 2 = q11EdgeS000G013082E2LogH4 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH4 = N3.frac (900809530017609414406612) (7980375008530534088053619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71823375076774806792482571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (1 : Int) * (71823375076774806792482571 : Int) = (126910761627950641605889 : Int) * 6529397734252255162952961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH5) = N3.frac (126910761627950641605889) (71823375076774806792482571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71823375076774806792482571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7980375008530534088053619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71823375076774806792482571 + (126910761627950641605889 : Int) * 9) * (7980375008530534088053619 : Int) = (900809530017609414406612 : Int) * 9 * 71823375076774806792482571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH5)) = N3.frac (900809530017609414406612) (7980375008530534088053619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7980375008530534088053619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7980375008530534088053619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (900809530017609414406612 : Int) * 7980375008530534088053619 = (900809530017609414406612 : Int) * 7980375008530534088053619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH5)) = q11EdgeS000G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 4 1 q11EdgeS000G013082E2LogH5 q11EdgeS000G013082E2LogH4 q11EdgeS000G013082E2LogH5_exact hBridge32
theorem q11EdgeS000G013082E2LogH3_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 3 3 = q11EdgeS000G013082E2LogH3 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH3 = N3.frac (52907299463936348278206216331173966154282840982335) (364749297494278135197847646431524701544318599711013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH4 = N3.frac (900809530017609414406612) (7980375008530534088053619) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7980375008530534088053619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52107042499182590742549663775932100220616942815859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (900809530017609414406612 : Int) * (52107042499182590742549663775932100220616942815859 : Int) = (114322423536251076522364650748837990523699738068 : Int) * 6529397734252255162952961 * 7980375008530534088053619 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH4) = N3.frac (114322423536251076522364650748837990523699738068) (52107042499182590742549663775932100220616942815859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52107042499182590742549663775932100220616942815859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364749297494278135197847646431524701544318599711013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52107042499182590742549663775932100220616942815859 + (114322423536251076522364650748837990523699738068 : Int) * 7) * (364749297494278135197847646431524701544318599711013 : Int) = (52907299463936348278206216331173966154282840982335 : Int) * 7 * 52107042499182590742549663775932100220616942815859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH4)) = N3.frac (52907299463936348278206216331173966154282840982335) (364749297494278135197847646431524701544318599711013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364749297494278135197847646431524701544318599711013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364749297494278135197847646431524701544318599711013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52907299463936348278206216331173966154282840982335 : Int) * 364749297494278135197847646431524701544318599711013 = (52907299463936348278206216331173966154282840982335 : Int) * 364749297494278135197847646431524701544318599711013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH4)) = q11EdgeS000G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 3 2 q11EdgeS000G013082E2LogH4 q11EdgeS000G013082E2LogH3 q11EdgeS000G013082E2LogH4_exact hBridge32
theorem q11EdgeS000G013082E2LogH2_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 2 4 = q11EdgeS000G013082E2LogH2 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH2 = N3.frac (2415165764982472560700778883038684748853217868483652289084360180431717513568) (11907966183146207137014846223220331592633396210066186433513160672991563297465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH3 = N3.frac (52907299463936348278206216331173966154282840982335) (364749297494278135197847646431524701544318599711013) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364749297494278135197847646431524701544318599711013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2381593236629241427402969244644066318526679242013237286702632134598312659493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (52907299463936348278206216331173966154282840982335 : Int) * (2381593236629241427402969244644066318526679242013237286702632134598312659493 : Int) = (6714505670646226659561927678923686065307725294083000476345609166680970815 : Int) * 6529397734252255162952961 * 364749297494278135197847646431524701544318599711013 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH3) = N3.frac (6714505670646226659561927678923686065307725294083000476345609166680970815) (2381593236629241427402969244644066318526679242013237286702632134598312659493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2381593236629241427402969244644066318526679242013237286702632134598312659493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11907966183146207137014846223220331592633396210066186433513160672991563297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2381593236629241427402969244644066318526679242013237286702632134598312659493 + (6714505670646226659561927678923686065307725294083000476345609166680970815 : Int) * 5) * (11907966183146207137014846223220331592633396210066186433513160672991563297465 : Int) = (2415165764982472560700778883038684748853217868483652289084360180431717513568 : Int) * 5 * 2381593236629241427402969244644066318526679242013237286702632134598312659493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH3)) = N3.frac (2415165764982472560700778883038684748853217868483652289084360180431717513568) (11907966183146207137014846223220331592633396210066186433513160672991563297465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11907966183146207137014846223220331592633396210066186433513160672991563297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11907966183146207137014846223220331592633396210066186433513160672991563297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2415165764982472560700778883038684748853217868483652289084360180431717513568 : Int) * 11907966183146207137014846223220331592633396210066186433513160672991563297465 = (2415165764982472560700778883038684748853217868483652289084360180431717513568 : Int) * 11907966183146207137014846223220331592633396210066186433513160672991563297465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH3)) = q11EdgeS000G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 2 3 q11EdgeS000G013082E2LogH3 q11EdgeS000G013082E2LogH2 q11EdgeS000G013082E2LogH3_exact hBridge32
theorem q11EdgeS000G013082E2LogH1_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 1 5 = q11EdgeS000G013082E2LogH1 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH1 = N3.frac (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907) (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH2 = N3.frac (2415165764982472560700778883038684748853217868483652289084360180431717513568) (11907966183146207137014846223220331592633396210066186433513160672991563297465) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11907966183146207137014846223220331592633396210066186433513160672991563297465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (2415165764982472560700778883038684748853217868483652289084360180431717513568 : Int) * (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) = (306510526691677636045475909775600300049896089492786067291978617766019458341949279985544689666201952 : Int) * 6529397734252255162952961 * 11907966183146207137014846223220331592633396210066186433513160672991563297465 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH2) = N3.frac (306510526691677636045475909775600300049896089492786067291978617766019458341949279985544689666201952) (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 + (306510526691677636045475909775600300049896089492786067291978617766019458341949279985544689666201952 : Int) * 3) * (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) = (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907 : Int) * 3 * 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH2)) = N3.frac (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907) (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907 : Int) * 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 = (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907 : Int) * 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH2)) = q11EdgeS000G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 1 4 q11EdgeS000G013082E2LogH2 q11EdgeS000G013082E2LogH1 q11EdgeS000G013082E2LogH2_exact hBridge32
theorem q11EdgeS000G013082E2LogH0_exact : hsum (q11EdgeS000G013082E2LogY ^ 2) 0 6 = q11EdgeS000G013082E2LogH0 := by
  have hBridge1 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt2 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge6 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge8 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082E2LogH0 = N3.frac (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588) (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082E2LogH1 = N3.frac (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907) (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865) := rfl
  have hInt19 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126910761627950641605889 : Int) * (26223792998620784243074562565490173704586378118176143224435418195318678145058679238865544994948049907 : Int) * (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) = (3328081542228683317529343012431190000917609132450118903533311658856793041866843607265054285279067366912325119244719397102323 : Int) * 6529397734252255162952961 * 77751847415787319821087259967143720213609446086050071471430318732657976060150189876640000915845543865 := rfl
  have hBridge23 : ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH1) = N3.frac (3328081542228683317529343012431190000917609132450118903533311658856793041866843607265054285279067366912325119244719397102323) (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 + (3328081542228683317529343012431190000917609132450118903533311658856793041866843607265054285279067366912325119244719397102323 : Int) * 1) * (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) = (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588 : Int) * 1 * 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH1)) = N3.frac (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588) (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588 : Int) * 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 = (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588 : Int) * 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082E2LogY ^ 2) * q11EdgeS000G013082E2LogH1)) = q11EdgeS000G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 0 5 q11EdgeS000G013082E2LogH1 q11EdgeS000G013082E2LogH0 q11EdgeS000G013082E2LogH1_exact hBridge32
theorem q11EdgeS000G013082E2LogP0_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082E2LogP0 := by
  have hBridge1 : q11EdgeS000G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082E2LogP1_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082E2LogP1 := by
  have hBridge1 : q11EdgeS000G013082E2LogP1 = N3.frac (126910761627950641605889) (6529397734252255162952961) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (126910761627950641605889 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 1 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP0 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126910761627950641605889 : Int) * 6529397734252255162952961 = (126910761627950641605889 : Int) * 6529397734252255162952961 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP0 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 0 q11EdgeS000G013082E2LogP0 q11EdgeS000G013082E2LogP1 q11EdgeS000G013082E2LogP0_exact hBridge19
theorem q11EdgeS000G013082E2LogP2_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082E2LogP2 := by
  have hBridge1 : q11EdgeS000G013082E2LogP2 = N3.frac (16106341416986508987605278436305653216799480321) (42633034772058483334813361271217172907777498667521) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP1 = N3.frac (126910761627950641605889) (6529397734252255162952961) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42633034772058483334813361271217172907777498667521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126910761627950641605889 : Int) * (126910761627950641605889 : Int) * (42633034772058483334813361271217172907777498667521 : Int) = (16106341416986508987605278436305653216799480321 : Int) * 6529397734252255162952961 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP1 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (16106341416986508987605278436305653216799480321) (42633034772058483334813361271217172907777498667521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42633034772058483334813361271217172907777498667521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42633034772058483334813361271217172907777498667521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16106341416986508987605278436305653216799480321 : Int) * 42633034772058483334813361271217172907777498667521 = (16106341416986508987605278436305653216799480321 : Int) * 42633034772058483334813361271217172907777498667521 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP1 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 1 q11EdgeS000G013082E2LogP1 q11EdgeS000G013082E2LogP2 q11EdgeS000G013082E2LogP1_exact hBridge19
theorem q11EdgeS000G013082E2LogP3_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082E2LogP3 := by
  have hBridge1 : q11EdgeS000G013082E2LogP3 = N3.frac (2044068056269563609070507155883975071398907187850375838912256093210369) (278368040644976270735411989633722037230391080235313449095112846901101479681) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP2 = N3.frac (16106341416986508987605278436305653216799480321) (42633034772058483334813361271217172907777498667521) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (42633034772058483334813361271217172907777498667521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278368040644976270735411989633722037230391080235313449095112846901101479681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16106341416986508987605278436305653216799480321 : Int) * (126910761627950641605889 : Int) * (278368040644976270735411989633722037230391080235313449095112846901101479681 : Int) = (2044068056269563609070507155883975071398907187850375838912256093210369 : Int) * 42633034772058483334813361271217172907777498667521 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP2 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (2044068056269563609070507155883975071398907187850375838912256093210369) (278368040644976270735411989633722037230391080235313449095112846901101479681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (278368040644976270735411989633722037230391080235313449095112846901101479681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (278368040644976270735411989633722037230391080235313449095112846901101479681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2044068056269563609070507155883975071398907187850375838912256093210369 : Int) * 278368040644976270735411989633722037230391080235313449095112846901101479681 = (2044068056269563609070507155883975071398907187850375838912256093210369 : Int) * 278368040644976270735411989633722037230391080235313449095112846901101479681 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP2 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 2 q11EdgeS000G013082E2LogP2 q11EdgeS000G013082E2LogP3 q11EdgeS000G013082E2LogP2_exact hBridge19
theorem q11EdgeS000G013082E2LogP4_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082E2LogP4 := by
  have hBridge1 : q11EdgeS000G013082E2LogP4 = N3.frac (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041) (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP3 = N3.frac (2044068056269563609070507155883975071398907187850375838912256093210369) (278368040644976270735411989633722037230391080235313449095112846901101479681) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (278368040644976270735411989633722037230391080235313449095112846901101479681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2044068056269563609070507155883975071398907187850375838912256093210369 : Int) * (126910761627950641605889 : Int) * (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 : Int) = (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041 : Int) * 278368040644976270735411989633722037230391080235313449095112846901101479681 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP3 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041) (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041 : Int) * 1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 = (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041 : Int) * 1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP3 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 3 q11EdgeS000G013082E2LogP3 q11EdgeS000G013082E2LogP4 q11EdgeS000G013082E2LogP3_exact hBridge19
theorem q11EdgeS000G013082E2LogP5_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082E2LogP5 := by
  have hBridge1 : q11EdgeS000G013082E2LogP5 = N3.frac (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449) (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP4 = N3.frac (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041) (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (259414233840534986185619453460388912284814223662811459197331230291555186031123893455666263041 : Int) * (126910761627950641605889 : Int) * (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 : Int) = (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449 : Int) * 1817575653875547736077364518712450602396064973440131540890578879464731907899614828285090930500285441 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP4 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449) (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449 : Int) * 11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 = (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449 : Int) * 11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP4 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 4 q11EdgeS000G013082E2LogP4 q11EdgeS000G013082E2LogP5 q11EdgeS000G013082E2LogP4_exact hBridge19
theorem q11EdgeS000G013082E2LogP6_exact : (q11EdgeS000G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082E2LogP6 := by
  have hBridge1 : q11EdgeS000G013082E2LogP6 = N3.frac (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161) (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761) := rfl
  have hBridge2 : q11EdgeS000G013082E2LogP5 = N3.frac (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449) (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801) := rfl
  have hBridge3 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hInt4 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge8 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge10 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge9.trans hBridge8
  have hInt11 : (11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32922457993833582325805519180655823241567692484875053676567384431314184285219020748980100159672443841630735728648449 : Int) * (126910761627950641605889 : Int) * (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 : Int) = (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161 : Int) * 11867674356247062548700084871868900238192684235337917664300496629828423445209023119544848629523097886054059477186178956140801 * 6529397734252255162952961 := rfl
  have hBridge15 : (q11EdgeS000G013082E2LogP5 * (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161) (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161 : Int) * 77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 = (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161 : Int) * 77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 := rfl
  have hBridge19 : (q11EdgeS000G013082E2LogP5 * (q11EdgeS000G013082E2LogY ^ 2)) = q11EdgeS000G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2LogY ^ 2) 5 q11EdgeS000G013082E2LogP5 q11EdgeS000G013082E2LogP6 q11EdgeS000G013082E2LogP5_exact hBridge19
def q11EdgeS000G013082E2LogPositive : QI := ⟨((-988890648781 : Rat) / 549755813888), ((-1977781297527 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082E2LogPositive_exact : logPos q11EdgeS000G013082E2LogArgument q11EdgeS000G013082E2LogK = q11EdgeS000G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082E2LogArgument q11EdgeS000G013082E2LogK q11EdgeS000G013082E2LogDown q11EdgeS000G013082E2LogUp q11EdgeS000G013082E2LogY q11EdgeS000G013082E2LogH0 q11EdgeS000G013082E2LogP6 q11EdgeS000G013082E2LogPositive
    q11EdgeS000G013082E2LogDown_exact q11EdgeS000G013082E2LogUp_exact q11EdgeS000G013082E2LogY_exact q11EdgeS000G013082E2LogH0_exact q11EdgeS000G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2LogDown = N3.frac (1455756994943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082E2LogUp = N3.frac (11373101523) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G013082E2LogY = N3.frac (356245367167) (2555268622719) := rfl
  have hBridge7 : q11EdgeS000G013082E2LogH0 = N3.frac (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588) (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265) := rfl
  have hBridge8 : q11EdgeS000G013082E2LogP6 = N3.frac (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161) (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1455756994943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455756994942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2555268622719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2555268622718 rfl
  have hInt15 : (0 : Int) * 2555268622719 ≤ (356245367167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356245367167 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (356245367167 : Int) * (511000817892797470123032973642378589079160212533016596765276778601517129309141721498905801214878254714780424976653485854236588 : Int) * (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) = (182041673992856937988748594358876993817724846341842252624750810509276438513975009625016154742540618514071101357592218471072953934545306196 : Int) * 2555268622719 * 507672736350568786805503630629947399078242603400566477861743466942660336267274877891640746929599187347868099857408766457134265 := rfl
  have hBridge21 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0) = N3.frac (182041673992856937988748594358876993817724846341842252624750810509276438513975009625016154742540618514071101357592218471072953934545306196) (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (182041673992856937988748594358876993817724846341842252624750810509276438513975009625016154742540618514071101357592218471072953934545306196 : Int) * (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) = (364083347985713875977497188717753987635449692683684505249501621018552877027950019250032309485081237028142202715184436942145907869090612392 : Int) * 1 * 1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) = N3.frac (364083347985713875977497188717753987635449692683684505249501621018552877027950019250032309485081237028142202715184436942145907869090612392) (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198004612507225660223258809573233971195233598364245103611873578808321374687457843166808014340747958830028243882237303286963775922642971111802302999964077527948159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (356245367167 : Int) * (4178214218661631860794855597458808979299441902042980480787395019035992488110285454927785192221672612760437518344964476927889453100889116161 : Int) * (198004612507225660223258809573233971195233598364245103611873578808321374687457843166808014340747958830028243882237303286963775922642971111802302999964077527948159 : Int) = (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 2555268622719 * 77488766052523161078246378105438507332566192953521115510450586496618985601267557270343470238633487876191971686668046771111428884526040935287655861761 := rfl
  have hBridge31 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) = N3.frac (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887) (198004612507225660223258809573233971195233598364245103611873578808321374687457843166808014340747958830028243882237303286963775922642971111802302999964077527948159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2555268622719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (356245367167 : Int) * (356245367167 : Int) * (6529397734252255162952961 : Int) = (126910761627950641605889 : Int) * 2555268622719 * 2555268622719 := rfl
  have hBridge36 : (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) = N3.frac (126910761627950641605889) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082E2LogY ^ 2) = (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogY) := pow_two q11EdgeS000G013082E2LogY
  have hBridge38 : (q11EdgeS000G013082E2LogY ^ 2) = N3.frac (126910761627950641605889) (6529397734252255162952961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6529397734252255162952961 - (126910761627950641605889 : Int) * 1) * (6529397734252255162952961 : Int) = (6402486972624304521347072 : Int) * 1 * 6529397734252255162952961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2)) = N3.frac (6402486972624304521347072) (6529397734252255162952961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (198004612507225660223258809573233971195233598364245103611873578808321374687457843166808014340747958830028243882237303286963775922642971111802302999964077527948159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6529397734252255162952961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (194156031489206697929383491073437179563554313219827528092692638323571984481836115603918517085757962536167188483226780340178298229646496489606587003774694921863168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6402486972624304521347072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 6529397734252255162952961 * (194156031489206697929383491073437179563554313219827528092692638323571984481836115603918517085757962536167188483226780340178298229646496489606587003774694921863168 : Int) = (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 198004612507225660223258809573233971195233598364245103611873578808321374687457843166808014340747958830028243882237303286963775922642971111802302999964077527948159 * (6402486972624304521347072 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))) = N3.frac (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887) (194156031489206697929383491073437179563554313219827528092692638323571984481836115603918517085757962536167188483226780340178298229646496489606587003774694921863168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (194156031489206697929383491073437179563554313219827528092692638323571984481836115603918517085757962536167188483226780340178298229646496489606587003774694921863168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * (97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 : Int) = (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 1 * 194156031489206697929383491073437179563554313219827528092692638323571984481836115603918517085757962536167188483226780340178298229646496489606587003774694921863168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2)))) = N3.frac (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887) (97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G013082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G013082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G013082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G013082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((11373101523 : Int) * 1099511627776 - (1455756994943 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1455756994943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1455756994943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1455756994943 : Int) = (1 : Int) * 1099511627776 * (1455756994943 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) / q11EdgeS000G013082E2LogDown) = N3.frac (1) (1455756994943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((364083347985713875977497188717753987635449692683684505249501621018552877027950019250032309485081237028142202715184436942145907869090612392 : Int) * 97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 - (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535) * (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) = (10489675015352824118625590475162039174726165900799908595323706995071503945600105830441508762884644370623706338853278307467058617678209356590059819753005705635456513 : Int) * 1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 * 97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) = N3.frac (10489675015352824118625590475162039174726165900799908595323706995071503945600105830441508762884644370623706338853278307467058617678209356590059819753005705635456513) (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10489675015352824118625590475162039174726165900799908595323706995071503945600105830441508762884644370623706338853278307467058617678209356590059819753005705635456513 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) * (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Int) = (-6411507376963659727265774493237432316337044386903871144566899848003092684987857490961159641922362948754969381646846325937507649870121217030057318137627597327741056525221920220111 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogK : Rat) * L2.hi)) = N3.frac (-6411507376963659727265774493237432316337044386903871144566899848003092684987857490961159641922362948754969381646846325937507649870121217030057318137627597327741056525221920220111) (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((364083347985713875977497188717753987635449692683684505249501621018552877027950019250032309485081237028142202715184436942145907869090612392 : Int) * 97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 + (1488469458429493065584248764781458556989046182831486428793119727821944098315102523879928465273115432387710273134364168248748078402313069880929558485887 : Int) * 1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535) * (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) = (10489675016498945601616300135661910723607888989681474156103951545242206136023002786144137706272189288884005221791815217780519027229745376959840883561321465669589503 : Int) * 1297240213806503910212770001968939792798077227310314449750178032874667783199508882701561753929937343509088569863516458953118198478212366535 * 97078015744603348964691745536718589781777156609913764046346319161785992240918057801959258542878981268083594241613390170089149114823248244803293501887347460931584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) = N3.frac (10489675016498945601616300135661910723607888989681474156103951545242206136023002786144137706272189288884005221791815217780519027229745376959840883561321465669589503) (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1455756994943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10489675016498945601616300135661910723607888989681474156103951545242206136023002786144137706272189288884005221791815217780519027229745376959840883561321465669589503 : Int) * 1455756994943 + (1 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) * (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) = (10489675016524619554200079892563358254124490880579776529073844116094752312121495611212354220857882662708661259316963828123933263068645765586875626214912663649360383 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 * 1455756994943 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) / q11EdgeS000G013082E2LogDown)) = N3.frac (10489675016524619554200079892563358254124490880579776529073844116094752312121495611212354220857882662708661259316963828123933263068645765586875626214912663649360383) (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10489675016524619554200079892563358254124490880579776529073844116094752312121495611212354220857882662708661259316963828123933263068645765586875626214912663649360383 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840) * (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Int) = (-6411507376851908606156134893858242257871797810034404562750408746079369582037292173864191155230745111912793147966053446449372197910558927349264626554992880365246046721957313141809 : Int) * 37375036061672289351406322031636657065984205294816799157843332877287607012753452253754314539008407788212183783021155215484322409206950574249267998226628772458659840 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) / q11EdgeS000G013082E2LogDown)) + ((q11EdgeS000G013082E2LogK : Rat) * L2.lo)) = N3.frac (-6411507376851908606156134893858242257871797810034404562750408746079369582037292173864191155230745111912793147966053446449372197910558927349264626554992880365246046721957313141809) (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1977781297562 : Int) * 3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 ≤ (-6411507376963659727265774493237432316337044386903871144566899848003092684987857490961159641922362948754969381646846325937507649870121217030057318137627597327741056525221920220111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177672852302163953475253944443229122387097130616919139937223616991074879945425447114808801182674281588769412951055854144309722555044951023429614946643516335220099149346178596864 rfl
  have hInt114 : (-6411507376963659727265774493237432316337044386903871144566899848003092684987857490961159641922362948754969381646846325937507649870121217030057318137627597327741056525221920220111 : Int) * 1099511627776 < ((-1977781297562 : Int)+1) * 3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386688344375262322865833590617334638941047447822488128381270500487067573510828773252080631629864608125679876658963373406609086306396715984900539303179936848779900850653821403135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogK : Rat) * L2.hi))) = N3.frac (-1977781297562) 1099511627776 := root129_rdn_cert (-1977781297562 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1977781297527 : Int)-1) * 3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 < (-6411507376851908606156134893858242257871797810034404562750408746079369582037292173864191155230745111912793147966053446449372197910558927349264626554992880365246046721957313141809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2861049242322421836000057995983933296189293109561886413881137538207931723130205591916688806813526335927028478520414580644852276660048036767235632694572679143765746662229688713215 rfl
  have hInt118 : (-6411507376851908606156134893858242257871797810034404562750408746079369582037292173864191155230745111912793147966053446449372197910558927349264626554992880365246046721957313141809 : Int) * 1099511627776 ≤ (-1977781297527 : Int) * 3564361196677426276341087535060563761328144578439407268318494117478142453456254220366889432812538889714449289610019227550918808861441667008330154249823453184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703311954355004440341029539076630465138851468877520854437356579270210730326048628450200625999012553787420811089604646906066532201393630241094521555250774040234253337770311286784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) / q11EdgeS000G013082E2LogDown)) + ((q11EdgeS000G013082E2LogK : Rat) * L2.lo))) = N3.frac (-1977781297527) 1099511627776 := root129_rup_cert (-1977781297527 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082E2LogPositive.lo = N3.frac (-988890648781) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G013082E2LogPositive.hi = N3.frac (-1977781297527) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1977781297562 : Int) * 549755813888 = (-988890648781 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogK : Rat) * L2.hi))) = q11EdgeS000G013082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1977781297527 : Int) * 1099511627776 = (-1977781297527 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082E2LogY * q11EdgeS000G013082E2LogP6) / ((1 : Rat) - (q11EdgeS000G013082E2LogY ^ 2))))) + ((q11EdgeS000G013082E2LogUp - q11EdgeS000G013082E2LogDown) / q11EdgeS000G013082E2LogDown)) + ((q11EdgeS000G013082E2LogK : Rat) * L2.lo))) = q11EdgeS000G013082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082E2LogValue : QI := ⟨((-988890648781 : Rat) / 549755813888), ((-1977781297527 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082E2LogValue_exact : logI q11EdgeS000G013082E2LogArgument = q11EdgeS000G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082E2LogArgument q11EdgeS000G013082E2LogK q11EdgeS000G013082E2LogPositive q11EdgeS000G013082E2LogValue q11EdgeS000G013082E2LogK_exact q11EdgeS000G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2LogArgument = N3.frac (25864984573224145075635289444428790561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (25864984573224145075635289444428790561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25864984573224145075635289444428790560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082E2LogPositive.lo = N3.frac (-988890648781) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G013082E2LogPositive.hi = N3.frac (-1977781297527) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082E2LogValue.lo = N3.frac (-988890648781) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G013082E2LogValue.hi = N3.frac (-1977781297527) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-988890648781 : Int) * 549755813888 = (-988890648781 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G013082E2LogPositive.lo = q11EdgeS000G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1977781297527 : Int) * 1099511627776 = (-1977781297527 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082E2LogPositive.hi = q11EdgeS000G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082E2AtanMagnitude : Rat := ((5077118177235832081 : Rat) / 296404432500000000)
def q11EdgeS000G013082E2AtanReduced : Rat := ((296404432500000000 : Rat) / 5077118177235832081)
def q11EdgeS000G013082E2AtanRatio : Rat := ((296404432500000000 : Rat) / 5077118177235832081)
def q11EdgeS000G013082E2AtanDown : Rat := ((64189981143 : Rat) / 1099511627776)
def q11EdgeS000G013082E2AtanUp : Rat := ((8023747643 : Rat) / 137438953472)
def q11EdgeS000G013082E2AtanIndex : Nat := 0
theorem q11EdgeS000G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082E2AtanArgument = q11EdgeS000G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082E2AtanArgument = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (5077118177235832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077118177235832081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082E2AtanMagnitude = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077118177235832081 : Int) * 296404432500000000 = (5077118177235832081 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082E2AtanArgument = q11EdgeS000G013082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082E2AtanMagnitude = q11EdgeS000G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G013082E2AtanMagnitude = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (5077118177235832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4780713744735832080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (5077118177235832081 : Int) = (296404432500000000 : Int) * 1 * (5077118177235832081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082E2AtanMagnitude) = N3.frac (296404432500000000) (5077118177235832081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082E2AtanReduced = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hInt14 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 5077118177235832081 = (296404432500000000 : Int) * 5077118177235832081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082E2AtanMagnitude) = q11EdgeS000G013082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082E2AtanIndex_exact : atIdx q11EdgeS000G013082E2AtanReduced = q11EdgeS000G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G013082E2AtanReduced = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077118177235832081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077118177235832080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 5077118177235832081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2705882717235832080 rfl
  have hBridge13 : q11EdgeS000G013082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082E2AtanIndex]
theorem q11EdgeS000G013082E2AtanRatio_exact : (q11EdgeS000G013082E2AtanReduced - (q11EdgeS000G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082E2AtanReduced * ((q11EdgeS000G013082E2AtanIndex : Rat) / 4)) = q11EdgeS000G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G013082E2AtanReduced = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 5077118177235832081) * (5077118177235832081 : Int) = (296404432500000000 : Int) * 5077118177235832081 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082E2AtanReduced - ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (5077118177235832081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077118177235832081 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082E2AtanReduced * ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082E2AtanReduced * ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (5077118177235832081 : Int) = (296404432500000000 : Int) * 5077118177235832081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082E2AtanReduced - ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082E2AtanReduced * ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (5077118177235832081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082E2AtanRatio = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hInt35 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077118177235832081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 5077118177235832081 = (296404432500000000 : Int) * 5077118177235832081 := rfl
  have hBridge38 : ((q11EdgeS000G013082E2AtanReduced - ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082E2AtanReduced * ((q11EdgeS000G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082E2AtanDown_exact : rdn q11EdgeS000G013082E2AtanRatio = q11EdgeS000G013082E2AtanDown := by
  have hBridge1 : q11EdgeS000G013082E2AtanRatio = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hInt2 : 0 < (5077118177235832081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64189981143 : Int) * 5077118177235832081 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545923976695551417 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((64189981143 : Int)+1) * 5077118177235832081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4531194200540280663 rfl
  have hBridge5 : (rdn q11EdgeS000G013082E2AtanRatio) = N3.frac (64189981143) 1099511627776 := root129_rdn_cert (64189981143 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64189981143 : Int) * 1099511627776 = (64189981143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082E2AtanRatio) = q11EdgeS000G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082E2AtanUp_exact : rup q11EdgeS000G013082E2AtanRatio = q11EdgeS000G013082E2AtanUp := by
  have hBridge1 : q11EdgeS000G013082E2AtanRatio = N3.frac (296404432500000000) (5077118177235832081) := rfl
  have hInt2 : 0 < (5077118177235832081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64189981144 : Int)-1) * 5077118177235832081 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545923976695551416 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (64189981144 : Int) * 5077118177235832081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4531194200540280664 rfl
  have hBridge5 : (rup q11EdgeS000G013082E2AtanRatio) = N3.frac (64189981144) 1099511627776 := root129_rup_cert (64189981144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082E2AtanUp = N3.frac (8023747643) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64189981144 : Int) * 137438953472 = (8023747643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082E2AtanRatio) = q11EdgeS000G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082E2AtanH0 : Rat := ((993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G013082E2AtanH1 : Rat := ((820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G013082E2AtanH2 : Rat := ((135716894823466031077791731131137441848986285500693631316169380041845713357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G013082E2AtanH3 : Rat := ((16034019901835861850784393050721626176491281636071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G013082E2AtanH4 : Rat := ((13261100832648672661489895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082E2AtanP1 : Rat := ((4120353679138695586449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082E2AtanP2 : Rat := ((16977314441191784780791635857442432032429601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082E2AtanP3 : Rat := ((69952540019659078148861196650294133201250788860846725497002076849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082E2AtanP4 : Rat := ((288229205635099123538032499111284933158802194457133624358054624062925901510943021019201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082E2AtanP5 : Rat := ((1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082E2AtanP6 : Rat := ((4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082E2AtanH6_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 6 0 = q11EdgeS000G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082E2AtanH5_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 5 1 = q11EdgeS000G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4120353679138695586449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH6)) = q11EdgeS000G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 5 0 q11EdgeS000G013082E2AtanH6 q11EdgeS000G013082E2AtanH5 q11EdgeS000G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb53586eb896c4a8 : q11EdgeS000G013082E2AtanH4 = N3.frac (13261100832648672661489895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanH4_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 4 2 = q11EdgeS000G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH4 = N3.frac (13261100832648672661489895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb53586eb896c4a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4120353679138695586449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4120353679138695586449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH5) = N3.frac (-4120353679138695586449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4120353679138695586449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261100832648672661489895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH5)) = N3.frac (13261100832648672661489895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261100832648672661489895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261100832648672661489895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH5)) = q11EdgeS000G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 4 1 q11EdgeS000G013082E2AtanH5 q11EdgeS000G013082E2AtanH4 q11EdgeS000G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b79c46d4f91dcb88 : q11EdgeS000G013082E2AtanH3 = N3.frac (16034019901835861850784393050721626176491281636071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanH3_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 3 3 = q11EdgeS000G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH3 = N3.frac (16034019901835861850784393050721626176491281636071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b79c46d4f91dcb88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH4 = N3.frac (13261100832648672661489895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb53586eb896c4a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4120353679138695586449 : Int) * (13261100832648672661489895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6071158400581464208020015593926719960568048095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH4) = N3.frac (-6071158400581464208020015593926719960568048095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6071158400581464208020015593926719960568048095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16034019901835861850784393050721626176491281636071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH4)) = N3.frac (16034019901835861850784393050721626176491281636071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16034019901835861850784393050721626176491281636071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16034019901835861850784393050721626176491281636071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH4)) = q11EdgeS000G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 3 2 q11EdgeS000G013082E2AtanH4 q11EdgeS000G013082E2AtanH3 q11EdgeS000G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_395b7a58997c05c7 : q11EdgeS000G013082E2AtanH2 = N3.frac (135716894823466031077791731131137441848986285500693631316169380041845713357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanH2_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 2 4 = q11EdgeS000G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH2 = N3.frac (135716894823466031077791731131137441848986285500693631316169380041845713357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_395b7a58997c05c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH3 = N3.frac (16034019901835861850784393050721626176491281636071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b79c46d4f91dcb88
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4120353679138695586449 : Int) * (16034019901835861850784393050721626176491281636071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-66065832893912460024435285213456773945994911745805691838859491537201879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH3) = N3.frac (-66065832893912460024435285213456773945994911745805691838859491537201879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-66065832893912460024435285213456773945994911745805691838859491537201879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135716894823466031077791731131137441848986285500693631316169380041845713357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH3)) = N3.frac (135716894823466031077791731131137441848986285500693631316169380041845713357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135716894823466031077791731131137441848986285500693631316169380041845713357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135716894823466031077791731131137441848986285500693631316169380041845713357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH3)) = q11EdgeS000G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 2 3 q11EdgeS000G013082E2AtanH3 q11EdgeS000G013082E2AtanH2 q11EdgeS000G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_812a128cd5c01b39 : q11EdgeS000G013082E2AtanH1 = N3.frac (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanH1_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 1 5 = q11EdgeS000G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH1 = N3.frac (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_812a128cd5c01b39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH2 = N3.frac (135716894823466031077791731131137441848986285500693631316169380041845713357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_395b7a58997c05c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4120353679138695586449 : Int) * (135716894823466031077791731131137441848986285500693631316169380041845713357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-559201606907147651001485368069125773666235241504994148609124966034243662882014937777425867499293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH2) = N3.frac (-559201606907147651001485368069125773666235241504994148609124966034243662882014937777425867499293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-559201606907147651001485368069125773666235241504994148609124966034243662882014937777425867499293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH2)) = N3.frac (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH2)) = q11EdgeS000G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 1 4 q11EdgeS000G013082E2AtanH2 q11EdgeS000G013082E2AtanH1 q11EdgeS000G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4a57fb423a7ec6a2 : q11EdgeS000G013082E2AtanH0 = N3.frac (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanH0_exact : hsum (-q11EdgeS000G013082E2AtanDown ^ 2) 0 6 = q11EdgeS000G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge8 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (-4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082E2AtanH0 = N3.frac (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a57fb423a7ec6a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082E2AtanH1 = N3.frac (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_812a128cd5c01b39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4120353679138695586449 : Int) * (820677404008828938769078900771070186801042535382796333983783644113451863436900566945508125868083881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1127160386997924000057762471156551563760962903183901040589102144870098739959296116086740994594787440634172333362406309523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH1) = N3.frac (-1127160386997924000057762471156551563760962903183901040589102144870098739959296116086740994594787440634172333362406309523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1127160386997924000057762471156551563760962903183901040589102144870098739959296116086740994594787440634172333362406309523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH1)) = N3.frac (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082E2AtanDown ^ 2)) * q11EdgeS000G013082E2AtanH1)) = q11EdgeS000G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082E2AtanDown ^ 2) 0 5 q11EdgeS000G013082E2AtanH1 q11EdgeS000G013082E2AtanH0 q11EdgeS000G013082E2AtanH1_exact hBridge33
theorem q11EdgeS000G013082E2AtanP0_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd269832e3e68214 : q11EdgeS000G013082E2AtanP1 = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP1_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP1 = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd269832e3e68214
  have hBridge2 : q11EdgeS000G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP0 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4120353679138695586449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4120353679138695586449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP0 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 0 q11EdgeS000G013082E2AtanP0 q11EdgeS000G013082E2AtanP1 q11EdgeS000G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3591ae647f89938a : q11EdgeS000G013082E2AtanP2 = N3.frac (16977314441191784780791635857442432032429601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP2_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP2 = N3.frac (16977314441191784780791635857442432032429601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3591ae647f89938a
  have hBridge2 : q11EdgeS000G013082E2AtanP1 = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd269832e3e68214
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4120353679138695586449 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16977314441191784780791635857442432032429601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP1 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (16977314441191784780791635857442432032429601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16977314441191784780791635857442432032429601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16977314441191784780791635857442432032429601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP1 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 1 q11EdgeS000G013082E2AtanP1 q11EdgeS000G013082E2AtanP2 q11EdgeS000G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4eef4976bcaa038f : q11EdgeS000G013082E2AtanP3 = N3.frac (69952540019659078148861196650294133201250788860846725497002076849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP3_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP3 = N3.frac (69952540019659078148861196650294133201250788860846725497002076849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4eef4976bcaa038f
  have hBridge2 : q11EdgeS000G013082E2AtanP2 = N3.frac (16977314441191784780791635857442432032429601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3591ae647f89938a
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16977314441191784780791635857442432032429601 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (69952540019659078148861196650294133201250788860846725497002076849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP2 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (69952540019659078148861196650294133201250788860846725497002076849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69952540019659078148861196650294133201250788860846725497002076849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (69952540019659078148861196650294133201250788860846725497002076849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP2 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 2 q11EdgeS000G013082E2AtanP2 q11EdgeS000G013082E2AtanP3 q11EdgeS000G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9628a61e5647eeef : q11EdgeS000G013082E2AtanP4 = N3.frac (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP4_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP4 = N3.frac (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9628a61e5647eeef
  have hBridge2 : q11EdgeS000G013082E2AtanP3 = N3.frac (69952540019659078148861196650294133201250788860846725497002076849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4eef4976bcaa038f
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69952540019659078148861196650294133201250788860846725497002076849 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP3 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP3 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 3 q11EdgeS000G013082E2AtanP3 q11EdgeS000G013082E2AtanP4 q11EdgeS000G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2b33342d1793832 : q11EdgeS000G013082E2AtanP5 = N3.frac (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP5_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP5 = N3.frac (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2b33342d1793832
  have hBridge2 : q11EdgeS000G013082E2AtanP4 = N3.frac (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9628a61e5647eeef
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288229205635099123538032499111284933158802194457133624358054624062925901510943021019201 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP4 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP4 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 4 q11EdgeS000G013082E2AtanP4 q11EdgeS000G013082E2AtanP5 q11EdgeS000G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6fb0bc0edb614d92 : q11EdgeS000G013082E2AtanP6 = N3.frac (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanP6_exact : (q11EdgeS000G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G013082E2AtanP6 = N3.frac (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6fb0bc0edb614d92
  have hBridge2 : q11EdgeS000G013082E2AtanP5 = N3.frac (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2b33342d1793832
  have hBridge3 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64189981143 : Int) * (64189981143 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4120353679138695586449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082E2AtanDown ^ 2) = (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanDown) := pow_two q11EdgeS000G013082E2AtanDown
  have hBridge10 : (q11EdgeS000G013082E2AtanDown ^ 2) = N3.frac (4120353679138695586449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187606267873804323906897192572100421978000448283121773324934668762535923036189470404731427481760816384407249 : Int) * (4120353679138695586449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082E2AtanP5 * (q11EdgeS000G013082E2AtanDown ^ 2)) = N3.frac (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082E2AtanP5 * (q11EdgeS000G013082E2AtanDown ^ 2)) = q11EdgeS000G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082E2AtanDown ^ 2) 5 q11EdgeS000G013082E2AtanP5 q11EdgeS000G013082E2AtanP6 q11EdgeS000G013082E2AtanP5_exact hBridge19
def q11EdgeS000G013082E2AtanSeries : QI := ⟨((1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Rat) / (5005 * 2 ^ 520)), ((1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G013082E2AtanShifted : QI := ⟨((1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Rat) / (5005 * 2 ^ 520)), ((1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G013082E2AtanPositive : QI := ⟨((495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G013082E2AtanValue : QI := ⟨((415747905501 : Rat) / 274877906944), ((831495811003 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_08c9383f01e30676 : q11EdgeS000G013082E2AtanSeries.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fefb5f50c60c1a0 : q11EdgeS000G013082E2AtanSeries.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanSeries_exact : atser q11EdgeS000G013082E2AtanRatio = q11EdgeS000G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082E2AtanRatio q11EdgeS000G013082E2AtanDown q11EdgeS000G013082E2AtanUp q11EdgeS000G013082E2AtanH0 q11EdgeS000G013082E2AtanP6 q11EdgeS000G013082E2AtanSeries
    q11EdgeS000G013082E2AtanDown_exact q11EdgeS000G013082E2AtanUp_exact q11EdgeS000G013082E2AtanH0_exact q11EdgeS000G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2AtanDown = N3.frac (64189981143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082E2AtanUp = N3.frac (8023747643) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G013082E2AtanH0 = N3.frac (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a57fb423a7ec6a2
  have hBridge7 : q11EdgeS000G013082E2AtanP6 = N3.frac (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6fb0bc0edb614d92
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64189981143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64189981143 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (64189981143 : Int) * (993039042676461883017471118750003020053175767336067151399214750123279235736524563816326720018258277662188548876145378640237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (63743157423664860520849743052109807588406403362566705792097320875420751067250963467726312273499039458839541076470305697443408011050891 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) = N3.frac (63743157423664860520849743052109807588406403362566705792097320875420751067250963467726312273499039458839541076470305697443408011050891) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64189981143 : Int) * (4893357855202004901529156979918164503454245758888969173075411094410143926370455615489130583479457839906459618331003442219301768801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) = N3.frac (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat)) = N3.frac (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((63743157423664860520849743052109807588406403362566705792097320875420751067250963467726312273499039458839541076470305697443408011050891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) - ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat))) = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((63743157423664860520849743052109807588406403362566705792097320875420751067250963467726312273499039458839541076470305697443408011050891 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (314104548451367619084950158405633809159899993626370655850418941467160131341635526390565750875010986071459155784558088088325070609962735719543 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1001789734831969005383357562064679232937744141222237657267204215548214347434990001377319655882859777453850252799753068440104099734045281751338507173430056060663 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) + ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat))) = N3.frac (1001789734831969005383357562064679232937744141222237657267204215548214347434990001377319655882859777453850252799753068440104099734045281751338507173430056060663) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8023747643 : Int) * 1099511627776 - (64189981143 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082E2AtanUp - q11EdgeS000G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1001789734831969005383357562064679232937744141222237657267204215548214347434990001377319655882859777453850252799753068440104099734045281751338507173430056060663 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) + ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G013082E2AtanUp - q11EdgeS000G013082E2AtanDown)) = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082E2AtanSeries.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08c9383f01e30676
  have hBridge52 : q11EdgeS000G013082E2AtanSeries.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fefb5f50c60c1a0
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) - ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat))) = q11EdgeS000G013082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanH0) + ((q11EdgeS000G013082E2AtanDown * q11EdgeS000G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G013082E2AtanUp - q11EdgeS000G013082E2AtanDown)) = q11EdgeS000G013082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9b92237f9fcda336 : q11EdgeS000G013082E2AtanShifted.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44b4053e5af75524 : q11EdgeS000G013082E2AtanShifted.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanShifted_exact : atanS q11EdgeS000G013082E2AtanReduced = q11EdgeS000G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082E2AtanReduced q11EdgeS000G013082E2AtanRatio q11EdgeS000G013082E2AtanIndex q11EdgeS000G013082E2AtanSeries q11EdgeS000G013082E2AtanShifted
    q11EdgeS000G013082E2AtanIndex_exact q11EdgeS000G013082E2AtanRatio_exact q11EdgeS000G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2AtanSeries.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08c9383f01e30676
  have hBridge5 : q11EdgeS000G013082E2AtanSeries.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fefb5f50c60c1a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082E2AtanSeries.lo) = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082E2AtanSeries.hi) = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082E2AtanShifted.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b92237f9fcda336
  have hBridge17 : q11EdgeS000G013082E2AtanShifted.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b4053e5af75524
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082E2AtanSeries.lo) = q11EdgeS000G013082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082E2AtanSeries.hi) = q11EdgeS000G013082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01f788e92a4dbcd5 : q11EdgeS000G013082E2AtanPositive.lo = N3.frac (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22a4cefcdf24e2ac : q11EdgeS000G013082E2AtanPositive.hi = N3.frac (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082E2AtanPositive_exact : atanP q11EdgeS000G013082E2AtanMagnitude = q11EdgeS000G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082E2AtanMagnitude q11EdgeS000G013082E2AtanReduced q11EdgeS000G013082E2AtanShifted q11EdgeS000G013082E2AtanPositive
    q11EdgeS000G013082E2AtanReduced_exact q11EdgeS000G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2AtanMagnitude = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (5077118177235832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4780713744735832080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082E2AtanShifted.lo = N3.frac (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b92237f9fcda336
  have hBridge24 : q11EdgeS000G013082E2AtanShifted.hi = N3.frac (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b4053e5af75524
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1001789734847593356877689103182744127072858938582509390971242396158264428017914986930112582811561909499683030115408002230366739881636998869613345041388038391543 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082E2AtanShifted.hi) = N3.frac (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1001789734831968763522855254511612537526122168884204604144209123242809342612405071664018522823504456718222079041293793416554145624317453741034137502123552012553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082E2AtanShifted.lo) = N3.frac (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082E2AtanPositive.lo = N3.frac (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f788e92a4dbcd5
  have hBridge46 : q11EdgeS000G013082E2AtanPositive.hi = N3.frac (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a4cefcdf24e2ac
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082E2AtanShifted.hi) = q11EdgeS000G013082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082E2AtanShifted.lo) = q11EdgeS000G013082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082E2AtanValue_exact : atanI q11EdgeS000G013082E2AtanArgument = q11EdgeS000G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082E2AtanArgument q11EdgeS000G013082E2AtanMagnitude q11EdgeS000G013082E2AtanPositive q11EdgeS000G013082E2AtanValue
    q11EdgeS000G013082E2AtanMagnitude_exact q11EdgeS000G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2AtanArgument = N3.frac (5077118177235832081) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (5077118177235832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077118177235832081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082E2AtanPositive.lo = N3.frac (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f788e92a4dbcd5
  have hBridge10 : q11EdgeS000G013082E2AtanPositive.hi = N3.frac (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22a4cefcdf24e2ac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662991622004 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285033471583381925839797021808530279285738526796127791730938903559247556864172838757081413339508730972000535025905817320823980613089131108044469614490843128901416527748661248 rfl
  have hInt13 : (495589554487850613226433125794052936511731972113232620461561861767888137390354034251077869535763027634573595521580539371002418601490248419251913161150591301765656856813531173 : Int) * 1099511627776 < ((1662991622004 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42632928267021875348523266843912395851147342012782993696338562387175436155935084186733922902314275158803222055262945787198666767153996736593715997205694471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G013082E2AtanPositive.lo) = N3.frac (1662991622004) 1099511627776 := root129_rdn_cert (1662991622004 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662991622006 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285038545567108362070182117644608323089712597317508556083673490189726393319041584034876452528893580227002289570612483549725086695080015485862162984989679807319828135344603135 rfl
  have hInt17 : (495589554488148628695807393932814759090266056499043676969780952842040095747984919171181956775416054675696880406565331297061493277119014467011325858258115046056863837118107611 : Int) * 1099511627776 ≤ (1662991622006 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42627854283295439118138171007834352047173271491402229343603975756696599701066338908938883712929425903801467510556279558297560685163112358776022626706857792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G013082E2AtanPositive.hi) = N3.frac (1662991622006) 1099511627776 := root129_rup_cert (1662991622006 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082E2AtanValue.lo = N3.frac (415747905501) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G013082E2AtanValue.hi = N3.frac (831495811003) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662991622004 : Int) * 274877906944 = (415747905501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082E2AtanPositive.lo) = q11EdgeS000G013082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662991622006 : Int) * 549755813888 = (831495811003 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082E2AtanPositive.hi) = q11EdgeS000G013082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082E2 : EV := ⟨⟨((-101090631715 : Rat) / 137438953472), ((-808725053711 : Rat) / 1099511627776)⟩, ⟨((-988890648781 : Rat) / 1099511627776), ((-1977781297527 : Rat) / 2199023255552)⟩, ⟨((415747905501 : Rat) / 274877906944), ((831495811003 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G013082E2AtU_exact : edge q11EdgeS000G013082E2U q11EdgeS000G013082Y = q11EdgeS000G013082E2 := by
  refine q11Edge082_exact q11EdgeS000G013082E2U q11EdgeS000G013082Y q11EdgeS000G013082E2LogArgument q11EdgeS000G013082E2AtanArgument q11EdgeS000G013082E2LogValue q11EdgeS000G013082E2AtanValue q11EdgeS000G013082E2
    q11EdgeS000G013082E2LogArgument_exact q11EdgeS000G013082E2AtanArgument_exact q11EdgeS000G013082E2LogValue_exact q11EdgeS000G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082E2U = N3.frac (5077118177235832081) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (5077118177235832081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077118177235832081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082E2LogValue.lo = N3.frac (-988890648781) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G013082E2LogValue.hi = N3.frac (-1977781297527) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-988890648781 : Int) * (1099511627776 : Int) = (-988890648781 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) = N3.frac (-988890648781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1977781297527 : Int) * (2199023255552 : Int) = (-1977781297527 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) = N3.frac (-1977781297527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082E2AtanValue.lo = N3.frac (415747905501) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G013082E2AtanValue.hi = N3.frac (831495811003) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-988890648781 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2088402276557 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2088402276557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077118177235832081 : Int) * (-2088402276557 : Int) * (13745368976461646451672350720000 : Int) = (-10603065159688237931434574825117 : Int) * 12501340258005845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (-10603065159688237931434574825117) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21477139025721322580738048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (415747905501 : Int) * (21477139025721322580738048 : Int) = (770184512456797082390625 : Int) * 2500268051601169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.lo) = N3.frac (770184512456797082390625) (21477139025721322580738048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21477139025721322580738048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (371496458823287741937090560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10603065159688237931434574825117 : Int) * 21477139025721322580738048 + (770184512456797082390625 : Int) * 13745368976461646451672350720000) * (371496458823287741937090560000 : Int) = (-273247218154483454019042562841 : Int) * 13745368976461646451672350720000 * 21477139025721322580738048 := rfl
  have hBridge57 : ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.lo)) = N3.frac (-273247218154483454019042562841) (371496458823287741937090560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1977781297527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4176804553079 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4176804553079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077118177235832081 : Int) * (-4176804553079 : Int) * (27490737952923292903344701440000 : Int) = (-21206130319198776726665895527399 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (-21206130319198776726665895527399) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (831495811003 : Int) * (42954278051442645161476096 : Int) = (1540369024915446692484375 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.hi) = N3.frac (1540369024915446692484375) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (742992917646575483874181120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21206130319198776726665895527399 : Int) * 42954278051442645161476096 + (1540369024915446692484375 : Int) * 27490737952923292903344701440000) * (742992917646575483874181120000 : Int) = (-546494436304132184958807987227 : Int) * 27490737952923292903344701440000 * 42954278051442645161476096 := rfl
  have hBridge77 : ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.hi)) = N3.frac (-546494436304132184958807987227) (742992917646575483874181120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (371496458823287741937090560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808725053720 : Int) * 371496458823287741937090560000 ≤ (-273247218154483454019042562841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353265924154722426170202128384 rfl
  have hInt80 : (-273247218154483454019042562841 : Int) * 1099511627776 < ((-808725053720 : Int)+1) * 371496458823287741937090560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18230534668565315766888431615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.lo))) = N3.frac (-808725053720) 1099511627776 := root129_rdn_cert (-808725053720 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (742992917646575483874181120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808725053711 : Int)-1) * 742992917646575483874181120000 < (-546494436304132184958807987227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78422749879042577427331022847 rfl
  have hInt84 : (-546494436304132184958807987227 : Int) * 1099511627776 ≤ (-808725053711 : Int) * 742992917646575483874181120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664570167767532906446850097152 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.hi))) = N3.frac (-808725053711) 1099511627776 := root129_rup_cert (-808725053711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082E2.g.lo = N3.frac (-101090631715) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808725053720 : Int) * 137438953472 = (-101090631715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.lo))) = q11EdgeS000G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082E2.g.hi = N3.frac (-808725053711) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808725053711 : Int) * 1099511627776 = (-808725053711 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082E2AtanValue.hi))) = q11EdgeS000G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082E2.l.lo = N3.frac (-988890648781) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-988890648781 : Int) * 1099511627776 = (-988890648781 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.lo) = q11EdgeS000G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082E2.l.hi = N3.frac (-1977781297527) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1977781297527 : Int) * 2199023255552 = (-1977781297527 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082E2LogValue.hi) = q11EdgeS000G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082E2.a.lo = N3.frac (415747905501) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415747905501 : Int) * 274877906944 = (415747905501 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G013082E2AtanValue.lo = q11EdgeS000G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082E2.a.hi = N3.frac (831495811003) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831495811003 : Int) * 549755813888 = (831495811003 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G013082E2AtanValue.hi = q11EdgeS000G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082E2_exact : edge (q11EdgeS000G013082X - 2) q11EdgeS000G013082Y = q11EdgeS000G013082E2 := by
  rw [q11EdgeS000G013082E2U_exact]
  exact q11EdgeS000G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
