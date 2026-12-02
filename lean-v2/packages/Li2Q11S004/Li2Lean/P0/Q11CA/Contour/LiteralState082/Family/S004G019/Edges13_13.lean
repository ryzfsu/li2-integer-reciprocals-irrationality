/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082F04U : Rat := ((1508375807674949280349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082F04LogArgument : Rat := ((2305842807995562156300640764329632997561801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082F04AtanArgument : Rat := ((1508375807674949280349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082F04U_exact : q11EdgeS004G019082X + frequencyEdge 4 = q11EdgeS004G019082F04U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 2 + (9 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (1508375807674949280349 : Int) * 229218770443457005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G019082X + frequencyEdge 4) = N3.frac (1508375807674949280349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082F04U = N3.frac (1508375807674949280349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1508375807674949280349 : Int) * 229218770443457005000 = (1508375807674949280349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X + frequencyEdge 4) = q11EdgeS004G019082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082F04LogArgument_exact : q11EdgeS004G019082F04U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082F04LogArgument := by
  have hBridge1 : q11EdgeS004G019082F04U = N3.frac (1508375807674949280349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1508375807674949280349 : Int) * (1508375807674949280349 : Int) * (52541244723610238664621815283570025000000 : Int) = (2275197577179055580316540764329632997561801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082F04U * q11EdgeS004G019082F04U) = N3.frac (2275197577179055580316540764329632997561801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04U ^ 2) = (q11EdgeS004G019082F04U * q11EdgeS004G019082F04U) := pow_two q11EdgeS004G019082F04U
  have hBridge8 : (q11EdgeS004G019082F04U ^ 2) = N3.frac (2275197577179055580316540764329632997561801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2275197577179055580316540764329632997561801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082F04U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082F04LogArgument = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 = (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082F04U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082F04AtanArgument_exact : q11EdgeS004G019082F04U / q11EdgeS004G019082Y = q11EdgeS004G019082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G019082F04U = N3.frac (1508375807674949280349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1508375807674949280349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (1508375807674949280349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082F04U / q11EdgeS004G019082Y) = N3.frac (1508375807674949280349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082F04AtanArgument = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1508375807674949280349 : Int) * 175057792790000000000 = (1508375807674949280349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082F04U / q11EdgeS004G019082Y) = q11EdgeS004G019082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082F04LogK : Int := 6
def q11EdgeS004G019082F04LogDown : Rat := ((753961540283 : Rat) / 1099511627776)
def q11EdgeS004G019082F04LogUp : Rat := ((188490385071 : Rat) / 274877906944)
def q11EdgeS004G019082F04LogY : Rat := ((-345550087493 : Rat) / 1853473168059)
theorem q11EdgeS004G019082F04LogK_exact : logRed q11EdgeS004G019082F04LogArgument = q11EdgeS004G019082F04LogK := by
  have hBridge1 : q11EdgeS004G019082F04LogArgument = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10630953118618995740326245364956714678201 : Int) * 2305842807995562156300640764329632997561801 + (-466553598409330449368205563065190176170053 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082F04LogArgument.num = (2305842807995562156300640764329632997561801 : Int) ∧ q11EdgeS004G019082F04LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (10630953118618995740326245364956714678201) (-466553598409330449368205563065190176170053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2305842807995562156300640764329632997561801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2305842807995562156300640764329632997561801 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2305842807995562156300640764329632997561801 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2305842807995562156300640764329632997561801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082F04LogArgument / pow2z (5 : Int)) = N3.frac (2305842807995562156300640764329632997561801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1681319831155527637267898089074240800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681319831155527637267898089074240799999999 rfl
  have hInt41 : (4 : Int) * 1681319831155527637267898089074240800000000 < (2305842807995562156300640764329632997561801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192249099364575919830329936691935792685402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G019082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G019082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2305842807995562156300640764329632997561801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G019082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G019082F04LogDown_exact : rdn (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK) = q11EdgeS004G019082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogArgument = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362639662311055274535796178148481600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2305842807995562156300640764329632997561801 : Int) * 1 * (3362639662311055274535796178148481600000000 : Int) = (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK) = N3.frac (2305842807995562156300640764329632997561801) (3362639662311055274535796178148481600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3362639662311055274535796178148481600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753961540283 : Int) * 3362639662311055274535796178148481600000000 ≤ (2305842807995562156300640764329632997561801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2032956010141746923321720368173763868184576 rfl
  have hInt18 : (2305842807995562156300640764329632997561801 : Int) * 1099511627776 < ((753961540283 : Int)+1) * 3362639662311055274535796178148481600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329683652169308351214075809974717731815423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK)) = N3.frac (753961540283) 1099511627776 := root129_rdn_cert (753961540283 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F04LogDown = N3.frac (753961540283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753961540283 : Int) * 1099511627776 = (753961540283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK)) = q11EdgeS004G019082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F04LogUp_exact : rup (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK) = q11EdgeS004G019082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G019082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogArgument = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362639662311055274535796178148481600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2305842807995562156300640764329632997561801 : Int) * 1 * (3362639662311055274535796178148481600000000 : Int) = (2305842807995562156300640764329632997561801 : Int) * 52541244723610238664621815283570025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK) = N3.frac (2305842807995562156300640764329632997561801) (3362639662311055274535796178148481600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3362639662311055274535796178148481600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753961540284 : Int)-1) * 3362639662311055274535796178148481600000000 < (2305842807995562156300640764329632997561801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032956010141746923321720368173763868184575 rfl
  have hInt18 : (2305842807995562156300640764329632997561801 : Int) * 1099511627776 ≤ (753961540284 : Int) * 3362639662311055274535796178148481600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329683652169308351214075809974717731815424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK)) = N3.frac (753961540284) 1099511627776 := root129_rup_cert (753961540284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F04LogUp = N3.frac (188490385071) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753961540284 : Int) * 274877906944 = (188490385071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082F04LogArgument / pow2z q11EdgeS004G019082F04LogK)) = q11EdgeS004G019082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F04LogY_exact : logCoordinate q11EdgeS004G019082F04LogDown = q11EdgeS004G019082F04LogY := by
  have hBridge1 : q11EdgeS004G019082F04LogDown = N3.frac (753961540283) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753961540283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345550087493 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082F04LogDown - (1 : Rat)) = N3.frac (-345550087493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753961540283 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853473168059 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082F04LogDown + (1 : Rat)) = N3.frac (1853473168059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345550087493 : Int) * 1099511627776 * (1853473168059 : Int) = (-345550087493 : Int) * 1099511627776 * (1853473168059 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082F04LogDown - (1 : Rat)) / (q11EdgeS004G019082F04LogDown + (1 : Rat))) = N3.frac (-345550087493) (1853473168059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082F04LogDown = ((q11EdgeS004G019082F04LogDown - (1 : Rat)) / (q11EdgeS004G019082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082F04LogDown = N3.frac (-345550087493) (1853473168059) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt23 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345550087493 : Int) * 1853473168059 = (-345550087493 : Int) * 1853473168059 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082F04LogDown = q11EdgeS004G019082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082F04LogH0 : Rat := ((62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724 : Rat) / 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795)
def q11EdgeS004G019082F04LogH1 : Rat := ((6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121 : Rat) / 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195)
def q11EdgeS004G019082F04LogH2 : Rat := ((1067161599785132045618737586864181268629177068247704903518616347633415290144 : Rat) / 5203041557398536698010025300920235224433652435902788964454228074379143790595)
def q11EdgeS004G019082F04LogH3 : Rat := ((44476058421326183720366454066776309743185571860845 : Rat) / 302910748206797628656933220557918597362212009337599)
def q11EdgeS004G019082F04LogH4 : Rat := ((1439393866613300230789916 : Rat) / 12596330210620442212034097)
def q11EdgeS004G019082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F04LogP1 : Rat := ((119404862966419955025049 : Rat) / 3435362784714666057827481)
def q11EdgeS004G019082F04LogP2 : Rat := ((14257521300029527661591894247093731906217452401 : Rat) / 11801717462602505012607787813944880416709558805361)
def q11EdgeS004G019082F04LogP3 : Rat := ((1702417377070839439900777105324154264363190474517159122107902920192649 : Rat) / 40543180966741844400078119227949884865716772227813939982760218761395925641)
def q11EdgeS004G019082F04LogP4 : Rat := ((203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801 : Rat) / 139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321)
def q11EdgeS004G019082F04LogP5 : Rat := ((24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249 : Rat) / 478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401)
def q11EdgeS004G019082F04LogP6 : Rat := ((2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201 : Rat) / 1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881)
theorem q11EdgeS004G019082F04LogH6_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 6 0 = q11EdgeS004G019082F04LogH6 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082F04LogH5_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 5 1 = q11EdgeS004G019082F04LogH5 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435362784714666057827481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH6)) = q11EdgeS004G019082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 5 0 q11EdgeS004G019082F04LogH6 q11EdgeS004G019082F04LogH5 q11EdgeS004G019082F04LogH6_exact hBridge32
theorem q11EdgeS004G019082F04LogH4_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 4 2 = q11EdgeS004G019082F04LogH4 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH4 = N3.frac (1439393866613300230789916) (12596330210620442212034097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37788990631861326636102291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (1 : Int) * (37788990631861326636102291 : Int) = (119404862966419955025049 : Int) * 3435362784714666057827481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH5) = N3.frac (119404862966419955025049) (37788990631861326636102291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37788990631861326636102291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12596330210620442212034097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37788990631861326636102291 + (119404862966419955025049 : Int) * 9) * (12596330210620442212034097 : Int) = (1439393866613300230789916 : Int) * 9 * 37788990631861326636102291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH5)) = N3.frac (1439393866613300230789916) (12596330210620442212034097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12596330210620442212034097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12596330210620442212034097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1439393866613300230789916 : Int) * 12596330210620442212034097 = (1439393866613300230789916 : Int) * 12596330210620442212034097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH5)) = q11EdgeS004G019082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 4 1 q11EdgeS004G019082F04LogH5 q11EdgeS004G019082F04LogH4 q11EdgeS004G019082F04LogH5_exact hBridge32
theorem q11EdgeS004G019082F04LogH3_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 3 3 = q11EdgeS004G019082F04LogH3 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH3 = N3.frac (44476058421326183720366454066776309743185571860845) (302910748206797628656933220557918597362212009337599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH4 = N3.frac (1439393866613300230789916) (12596330210620442212034097) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12596330210620442212034097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43272964029542518379561888651131228194601715619657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (1439393866613300230789916 : Int) * (43272964029542518379561888651131228194601715619657 : Int) = (171870627397666477257795059377868792654836605884 : Int) * 3435362784714666057827481 * 12596330210620442212034097 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH4) = N3.frac (171870627397666477257795059377868792654836605884) (43272964029542518379561888651131228194601715619657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43272964029542518379561888651131228194601715619657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302910748206797628656933220557918597362212009337599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43272964029542518379561888651131228194601715619657 + (171870627397666477257795059377868792654836605884 : Int) * 7) * (302910748206797628656933220557918597362212009337599 : Int) = (44476058421326183720366454066776309743185571860845 : Int) * 7 * 43272964029542518379561888651131228194601715619657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH4)) = N3.frac (44476058421326183720366454066776309743185571860845) (302910748206797628656933220557918597362212009337599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302910748206797628656933220557918597362212009337599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302910748206797628656933220557918597362212009337599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44476058421326183720366454066776309743185571860845 : Int) * 302910748206797628656933220557918597362212009337599 = (44476058421326183720366454066776309743185571860845 : Int) * 302910748206797628656933220557918597362212009337599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH4)) = q11EdgeS004G019082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 3 2 q11EdgeS004G019082F04LogH4 q11EdgeS004G019082F04LogH3 q11EdgeS004G019082F04LogH4_exact hBridge32
theorem q11EdgeS004G019082F04LogH2_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 2 4 = q11EdgeS004G019082F04LogH2 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH2 = N3.frac (1067161599785132045618737586864181268629177068247704903518616347633415290144) (5203041557398536698010025300920235224433652435902788964454228074379143790595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH3 = N3.frac (44476058421326183720366454066776309743185571860845) (302910748206797628656933220557918597362212009337599) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302910748206797628656933220557918597362212009337599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1040608311479707339602005060184047044886730487180557792890845614875828758119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (44476058421326183720366454066776309743185571860845 : Int) * (1040608311479707339602005060184047044886730487180557792890845614875828758119 : Int) = (5310657661084941203346505336026844748489316213429422125554146551517306405 : Int) * 3435362784714666057827481 * 302910748206797628656933220557918597362212009337599 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH3) = N3.frac (5310657661084941203346505336026844748489316213429422125554146551517306405) (1040608311479707339602005060184047044886730487180557792890845614875828758119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1040608311479707339602005060184047044886730487180557792890845614875828758119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5203041557398536698010025300920235224433652435902788964454228074379143790595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1040608311479707339602005060184047044886730487180557792890845614875828758119 + (5310657661084941203346505336026844748489316213429422125554146551517306405 : Int) * 5) * (5203041557398536698010025300920235224433652435902788964454228074379143790595 : Int) = (1067161599785132045618737586864181268629177068247704903518616347633415290144 : Int) * 5 * 1040608311479707339602005060184047044886730487180557792890845614875828758119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH3)) = N3.frac (1067161599785132045618737586864181268629177068247704903518616347633415290144) (5203041557398536698010025300920235224433652435902788964454228074379143790595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5203041557398536698010025300920235224433652435902788964454228074379143790595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5203041557398536698010025300920235224433652435902788964454228074379143790595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1067161599785132045618737586864181268629177068247704903518616347633415290144 : Int) * 5203041557398536698010025300920235224433652435902788964454228074379143790595 = (1067161599785132045618737586864181268629177068247704903518616347633415290144 : Int) * 5203041557398536698010025300920235224433652435902788964454228074379143790595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH3)) = q11EdgeS004G019082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 2 3 q11EdgeS004G019082F04LogH3 q11EdgeS004G019082F04LogH2 q11EdgeS004G019082F04LogH3_exact hBridge32
theorem q11EdgeS004G019082F04LogH1_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 1 5 = q11EdgeS004G019082F04LogH1 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH1 = N3.frac (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121) (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH2 = N3.frac (1067161599785132045618737586864181268629177068247704903518616347633415290144) (5203041557398536698010025300920235224433652435902788964454228074379143790595) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5203041557398536698010025300920235224433652435902788964454228074379143790595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (1067161599785132045618737586864181268629177068247704903518616347633415290144 : Int) * (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) = (127424284585369186827689718282666675588446227561494876402234857514389291778721662217145843122817056 : Int) * 3435362784714666057827481 * 5203041557398536698010025300920235224433652435902788964454228074379143790595 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH2) = N3.frac (127424284585369186827689718282666675588446227561494876402234857514389291778721662217145843122817056) (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 + (127424284585369186827689718282666675588446227561494876402234857514389291778721662217145843122817056 : Int) * 3) * (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) = (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121 : Int) * 3 * 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH2)) = N3.frac (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121) (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121 : Int) * 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 = (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121 : Int) * 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH2)) = q11EdgeS004G019082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 1 4 q11EdgeS004G019082F04LogH2 q11EdgeS004G019082F04LogH1 q11EdgeS004G019082F04LogH2_exact hBridge32
theorem q11EdgeS004G019082F04LogH0_exact : hsum (q11EdgeS004G019082F04LogY ^ 2) 0 6 = q11EdgeS004G019082F04LogH0 := by
  have hBridge1 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt2 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge6 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge8 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F04LogH0 = N3.frac (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724) (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F04LogH1 = N3.frac (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121) (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195) := rfl
  have hInt19 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119404862966419955025049 : Int) * (6085536062455625862474508787674033380998510821188385629241111048852051469773903906735776048756264121 : Int) * (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) = (726642599614720875014079428647907200301688472165031407102842413408643559773713140924321320552926393892487334030230214966929 : Int) * 3435362784714666057827481 * 17874335333610770026940457208174100116230193780880672258516628574012986533985546733555890616900341195 := rfl
  have hBridge23 : ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH1) = N3.frac (726642599614720875014079428647907200301688472165031407102842413408643559773713140924321320552926393892487334030230214966929) (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 + (726642599614720875014079428647907200301688472165031407102842413408643559773713140924321320552926393892487334030230214966929 : Int) * 1) * (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) = (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724 : Int) * 1 * 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH1)) = N3.frac (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724) (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724 : Int) * 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 = (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724 : Int) * 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F04LogY ^ 2) * q11EdgeS004G019082F04LogH1)) = q11EdgeS004G019082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 0 5 q11EdgeS004G019082F04LogH1 q11EdgeS004G019082F04LogH0 q11EdgeS004G019082F04LogH1_exact hBridge32
theorem q11EdgeS004G019082F04LogP0_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F04LogP0 := by
  have hBridge1 : q11EdgeS004G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082F04LogP1_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F04LogP1 := by
  have hBridge1 : q11EdgeS004G019082F04LogP1 = N3.frac (119404862966419955025049) (3435362784714666057827481) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119404862966419955025049 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP0 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119404862966419955025049 : Int) * 3435362784714666057827481 = (119404862966419955025049 : Int) * 3435362784714666057827481 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP0 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 0 q11EdgeS004G019082F04LogP0 q11EdgeS004G019082F04LogP1 q11EdgeS004G019082F04LogP0_exact hBridge19
theorem q11EdgeS004G019082F04LogP2_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F04LogP2 := by
  have hBridge1 : q11EdgeS004G019082F04LogP2 = N3.frac (14257521300029527661591894247093731906217452401) (11801717462602505012607787813944880416709558805361) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP1 = N3.frac (119404862966419955025049) (3435362784714666057827481) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11801717462602505012607787813944880416709558805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119404862966419955025049 : Int) * (119404862966419955025049 : Int) * (11801717462602505012607787813944880416709558805361 : Int) = (14257521300029527661591894247093731906217452401 : Int) * 3435362784714666057827481 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP1 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (14257521300029527661591894247093731906217452401) (11801717462602505012607787813944880416709558805361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11801717462602505012607787813944880416709558805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11801717462602505012607787813944880416709558805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14257521300029527661591894247093731906217452401 : Int) * 11801717462602505012607787813944880416709558805361 = (14257521300029527661591894247093731906217452401 : Int) * 11801717462602505012607787813944880416709558805361 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP1 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 1 q11EdgeS004G019082F04LogP1 q11EdgeS004G019082F04LogP2 q11EdgeS004G019082F04LogP1_exact hBridge19
theorem q11EdgeS004G019082F04LogP3_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F04LogP3 := by
  have hBridge1 : q11EdgeS004G019082F04LogP3 = N3.frac (1702417377070839439900777105324154264363190474517159122107902920192649) (40543180966741844400078119227949884865716772227813939982760218761395925641) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP2 = N3.frac (14257521300029527661591894247093731906217452401) (11801717462602505012607787813944880416709558805361) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (11801717462602505012607787813944880416709558805361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40543180966741844400078119227949884865716772227813939982760218761395925641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14257521300029527661591894247093731906217452401 : Int) * (119404862966419955025049 : Int) * (40543180966741844400078119227949884865716772227813939982760218761395925641 : Int) = (1702417377070839439900777105324154264363190474517159122107902920192649 : Int) * 11801717462602505012607787813944880416709558805361 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP2 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (1702417377070839439900777105324154264363190474517159122107902920192649) (40543180966741844400078119227949884865716772227813939982760218761395925641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40543180966741844400078119227949884865716772227813939982760218761395925641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40543180966741844400078119227949884865716772227813939982760218761395925641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1702417377070839439900777105324154264363190474517159122107902920192649 : Int) * 40543180966741844400078119227949884865716772227813939982760218761395925641 = (1702417377070839439900777105324154264363190474517159122107902920192649 : Int) * 40543180966741844400078119227949884865716772227813939982760218761395925641 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP2 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 2 q11EdgeS004G019082F04LogP2 q11EdgeS004G019082F04LogP3 q11EdgeS004G019082F04LogP2_exact hBridge19
theorem q11EdgeS004G019082F04LogP4_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F04LogP4 := by
  have hBridge1 : q11EdgeS004G019082F04LogP4 = N3.frac (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801) (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP3 = N3.frac (1702417377070839439900777105324154264363190474517159122107902920192649) (40543180966741844400078119227949884865716772227813939982760218761395925641) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (40543180966741844400078119227949884865716772227813939982760218761395925641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1702417377070839439900777105324154264363190474517159122107902920192649 : Int) * (119404862966419955025049 : Int) * (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 : Int) = (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801 : Int) * 40543180966741844400078119227949884865716772227813939982760218761395925641 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP3 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801) (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801 : Int) * 139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 = (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801 : Int) * 139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP3 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 3 q11EdgeS004G019082F04LogP3 q11EdgeS004G019082F04LogP4 q11EdgeS004G019082F04LogP3_exact hBridge19
theorem q11EdgeS004G019082F04LogP5_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F04LogP5 := by
  have hBridge1 : q11EdgeS004G019082F04LogP5 = N3.frac (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249) (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP4 = N3.frac (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801) (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203276913620795672528172120153371776925472266779633283814670421006539631386067298158700664801 : Int) * (119404862966419955025049 : Int) * (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 : Int) = (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249 : Int) * 139280535067096909300834731492265715191404107383485757858571131745555739225861403118617329482340321 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP4 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249) (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249 : Int) * 478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 = (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249 : Int) * 478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP4 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 4 q11EdgeS004G019082F04LogP4 q11EdgeS004G019082F04LogP5 q11EdgeS004G019082F04LogP4_exact hBridge19
theorem q11EdgeS004G019082F04LogP6_exact : (q11EdgeS004G019082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F04LogP6 := by
  have hBridge1 : q11EdgeS004G019082F04LogP6 = N3.frac (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201) (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881) := rfl
  have hBridge2 : q11EdgeS004G019082F04LogP5 = N3.frac (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249) (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401) := rfl
  have hBridge3 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hInt4 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge8 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge10 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge9.trans hBridge8
  have hInt11 : (478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24272252015127893327463707437318923250515129491956052719624903067006816518428999104985064119964341549029796907600249 : Int) * (119404862966419955025049 : Int) * (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 : Int) = (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201 : Int) * 478479166804650736062015471747933023777088396332043888731029417081679116711325380709930321286722693853024258758560748161401 * 3435362784714666057827481 := rfl
  have hBridge15 : (q11EdgeS004G019082F04LogP5 * (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201) (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201 : Int) * 1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 = (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201 : Int) * 1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 := rfl
  have hBridge19 : (q11EdgeS004G019082F04LogP5 * (q11EdgeS004G019082F04LogY ^ 2)) = q11EdgeS004G019082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04LogY ^ 2) 5 q11EdgeS004G019082F04LogP5 q11EdgeS004G019082F04LogP6 q11EdgeS004G019082F04LogP5_exact hBridge19
def q11EdgeS004G019082F04LogPositive : QI := ⟨((4157916532149 : Rat) / 1099511627776), ((4157916533649 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082F04LogPositive_exact : logPos q11EdgeS004G019082F04LogArgument q11EdgeS004G019082F04LogK = q11EdgeS004G019082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082F04LogArgument q11EdgeS004G019082F04LogK q11EdgeS004G019082F04LogDown q11EdgeS004G019082F04LogUp q11EdgeS004G019082F04LogY q11EdgeS004G019082F04LogH0 q11EdgeS004G019082F04LogP6 q11EdgeS004G019082F04LogPositive
    q11EdgeS004G019082F04LogDown_exact q11EdgeS004G019082F04LogUp_exact q11EdgeS004G019082F04LogY_exact q11EdgeS004G019082F04LogH0_exact q11EdgeS004G019082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04LogDown = N3.frac (753961540283) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F04LogUp = N3.frac (188490385071) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G019082F04LogY = N3.frac (-345550087493) (1853473168059) := rfl
  have hBridge7 : q11EdgeS004G019082F04LogH0 = N3.frac (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724) (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795) := rfl
  have hBridge8 : q11EdgeS004G019082F04LogP6 = N3.frac (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201) (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753961540283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753961540282 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853473168059 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853473168058 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345550087493 : Int) * 1 < (0 : Int) * 1853473168059 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345550087492 rfl
  have hBridge16 : q11EdgeS004G019082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082F04LogY) = N3.frac (345550087493) (1853473168059) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345550087493) (1853473168059))
  have hInt18 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345550087493 : Int) * (62131469006211565336306064969632645251694699334777330460918284272224130204393803665365379219015672105030600541378859562346724 : Int) * (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) = (-21469534551165024162429046719683102954792134361656635438443287147390494021834102829594070882943989505231523502515798088629470166601922932 : Int) * 1853473168059 * 61404826406596844461291985540984738051393010862612299053815441858815486644620090524441057898462745711138113207348629347379795 := rfl
  have hBridge22 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0) = N3.frac (-21469534551165024162429046719683102954792134361656635438443287147390494021834102829594070882943989505231523502515798088629470166601922932) (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21469534551165024162429046719683102954792134361656635438443287147390494021834102829594070882943989505231523502515798088629470166601922932 : Int) * (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) = (-42939069102330048324858093439366205909584268723313270876886574294780988043668205659188141765887979010463047005031596177258940333203845864 : Int) * 1 * 113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) = N3.frac (-42939069102330048324858093439366205909584268723313270876886574294780988043668205659188141765887979010463047005031596177258940333203845864) (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3046645635708599229376938923944395272071547759833611051222339830632582732212374777419702443251715277098147353843831007390838754281320246534583739226898415399979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345550087493 : Int) * (2898224925752756715933078426060654686382908001907829463989031052400859282912308896287728826010327588651593566199027895574457179307273637201 : Int) * (3046645635708599229376938923944395272071547759833611051222339830632582732212374777419702443251715277098147353843831007390838754281320246534583739226898415399979 : Int) = (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 1853473168059 * 1643749522901978156678512117905320039202819405217656059596379397447201861927892698561016759232964136604864230645363201601396112245655058715201260881 := rfl
  have hBridge32 : ((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) = N3.frac (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093) (3046645635708599229376938923944395272071547759833611051222339830632582732212374777419702443251715277098147353843831007390838754281320246534583739226898415399979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853473168059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345550087493 : Int) * (-345550087493 : Int) * (3435362784714666057827481 : Int) = (119404862966419955025049 : Int) * 1853473168059 * 1853473168059 := rfl
  have hBridge37 : (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) = N3.frac (119404862966419955025049) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082F04LogY ^ 2) = (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogY) := pow_two q11EdgeS004G019082F04LogY
  have hBridge39 : (q11EdgeS004G019082F04LogY ^ 2) = N3.frac (119404862966419955025049) (3435362784714666057827481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435362784714666057827481 - (119404862966419955025049 : Int) * 1) * (3435362784714666057827481 : Int) = (3315957921748246102802432 : Int) * 1 * 3435362784714666057827481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2)) = N3.frac (3315957921748246102802432) (3435362784714666057827481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3046645635708599229376938923944395272071547759833611051222339830632582732212374777419702443251715277098147353843831007390838754281320246534583739226898415399979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435362784714666057827481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2940751636315681589170557766114200958012548707115814877129149590836116777361102155115851560406040182915839732950069638618988407540178405792113699186575239282688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3315957921748246102802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 3435362784714666057827481 * (2940751636315681589170557766114200958012548707115814877129149590836116777361102155115851560406040182915839732950069638618988407540178405792113699186575239282688 : Int) = (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 3046645635708599229376938923944395272071547759833611051222339830632582732212374777419702443251715277098147353843831007390838754281320246534583739226898415399979 * (3315957921748246102802432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))) = N3.frac (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093) (2940751636315681589170557766114200958012548707115814877129149590836116777361102155115851560406040182915839732950069638618988407540178405792113699186575239282688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2940751636315681589170557766114200958012548707115814877129149590836116777361102155115851560406040182915839732950069638618988407540178405792113699186575239282688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * (1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 : Int) = (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 1 * 2940751636315681589170557766114200958012548707115814877129149590836116777361102155115851560406040182915839732950069638618988407540178405792113699186575239282688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2)))) = N3.frac (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093) (1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G019082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G019082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188490385071 : Int) * 1099511627776 - (753961540283 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753961540283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753961540283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753961540283 : Int) = (1 : Int) * 1099511627776 * (753961540283 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) / q11EdgeS004G019082F04LogDown) = N3.frac (1) (753961540283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42939069102330048324858093439366205909584268723313270876886574294780988043668205659188141765887979010463047005031596177258940333203845864 : Int) * 1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 - (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905) * (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) = (-30510888557017219162377523239005188669660597468498194491419654213319503930523236742673337610211783750776139073233599268696531556508850219253106036906866194991811 : Int) * 113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 * 1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) = N3.frac (-30510888557017219162377523239005188669660597468498194491419654213319503930523236742673337610211783750776139073233599268696531556508850219253106036906866194991811) (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30510888557017219162377523239005188669660597468498194491419654213319503930523236742673337610211783750776139073233599268696531556508850219253106036906866194991811 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) * (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Int) = (29165341648145746383194774884430883769157595287793763247231773255305621627160887640653538392789544460469342564255222029110690923958546502379874041851945176979382199551426408109 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogK : Rat) * L2.lo)) = N3.frac (29165341648145746383194774884430883769157595287793763247231773255305621627160887640653538392789544460469342564255222029110690923958546502379874041851945176979382199551426408109) (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42939069102330048324858093439366205909584268723313270876886574294780988043668205659188141765887979010463047005031596177258940333203845864 : Int) * 1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 + (1001481876668258512076618597258089958204474335759020282203132972949410792918729578958866958730126872380149870693949976767301345805610394466097889627093 : Int) * 113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905) * (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) = (-30510888446854212728869086910577142971270702066006017557927423170974876906088049521613083924736418290462183111417113492362034112105702180635962645636098336011581 : Int) * 113812198133947994160463323636875403422683650201616618323932835153553659828335803052815134353277190039210873568924253596179370269335967905 * 1470375818157840794585278883057100479006274353557907438564574795418058388680551077557925780203020091457919866475034819309494203770089202896056849593287619641344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) = N3.frac (-30510888446854212728869086910577142971270702066006017557927423170974876906088049521613083924736418290462183111417113492362034112105702180635962645636098336011581) (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753961540283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-30510888446854212728869086910577142971270702066006017557927423170974876906088049521613083924736418290462183111417113492362034112105702180635962645636098336011581 : Int) * 753961540283 + (1 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) * (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) = (-30510888446746951727242496805938827681401278090729641916217010989317699848569953699245527627984640360343343162622704314478359677305032751053698465970511728129341 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 * 753961540283 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) / q11EdgeS004G019082F04LogDown)) = N3.frac (-30510888446746951727242496805938827681401278090729641916217010989317699848569953699245527627984640360343343162622704314478359677305032751053698465970511728129341) (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30510888446746951727242496805938827681401278090729641916217010989317699848569953699245527627984640360343343162622704314478359677305032751053698465970511728129341 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920) * (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Int) = (29165341658661938574854726137659877037215653207217571891838813065550745827665151778485776518637525460037033548797867634617519750399412873398430699469560295370244546235480297811 : Int) * 80870669998681243702190338568140526345345089445684909121051613747993211377430309265685917911166105030185592656126915062022181207354906159283126727630819080273920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) / q11EdgeS004G019082F04LogDown)) + ((q11EdgeS004G019082F04LogK : Rat) * L2.hi)) = N3.frac (29165341658661938574854726137659877037215653207217571891838813065550745827665151778485776518637525460037033548797867634617519750399412873398430699469560295370244546235480297811) (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4157916532149 : Int) * 7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 ≤ (29165341648145746383194774884430883769157595287793763247231773255305621627160887640653538392789544460469342564255222029110690923958546502379874041851945176979382199551426408109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4427902940199393393192971314918671492028551267013785960064555451635324468169888154099526425685689032711834194300126460690395892955744998039218357534373211628107002599476035584 rfl
  have hInt115 : (29165341648145746383194774884430883769157595287793763247231773255305621627160887640653538392789544460469342564255222029110690923958546502379874041851945176979382199551426408109 : Int) * 1099511627776 < ((4157916532149 : Int)+1) * 7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3284525152631383174475022094060794597729853411873095784420499875588759563643762860770727891709149780133929265489809134061170155414130543579426998417967780371892997400523964415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogK : Rat) * L2.lo))) = N3.frac (4157916532149) 1099511627776 := root129_rdn_cert (4157916532149 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4157916533649 : Int)-1) * 7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 < (29165341658661938574854726137659877037215653207217571891838813065550745827665151778485776518637525460037033548797867634617519750399412873398430699469560295370244546235480297811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173786444159292365492415494960172403139628457004676608417291206467422996492382623949433808613775289156732569493182371889661592823489830915738777979238810559435251349859598335 rfl
  have hInt119 : (29165341658661938574854726137659877037215653207217571891838813065550745827665151778485776518637525460037033548797867634617519750399412873398430699469560295370244546235480297811 : Int) * 1099511627776 ≤ (4157916533649 : Int) * 7712428092830776567667993408979466089758404678886881744485055327224084031813651014870254317394838812845763459789935594751566048369875541618645355952340992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1538641648671484202175577914019293686618776221882205136067764120756661035321268390920820508781063523689030890296753222861904455546385710702906577973102181440564748650140401664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) / q11EdgeS004G019082F04LogDown)) + ((q11EdgeS004G019082F04LogK : Rat) * L2.hi))) = N3.frac (4157916533649) 1099511627776 := root129_rup_cert (4157916533649 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082F04LogPositive.lo = N3.frac (4157916532149) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G019082F04LogPositive.hi = N3.frac (4157916533649) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4157916532149 : Int) * 1099511627776 = (4157916532149 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogK : Rat) * L2.lo))) = q11EdgeS004G019082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4157916533649 : Int) * 1099511627776 = (4157916533649 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082F04LogY * q11EdgeS004G019082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F04LogY) * q11EdgeS004G019082F04LogP6) / ((1 : Rat) - (q11EdgeS004G019082F04LogY ^ 2))))) + ((q11EdgeS004G019082F04LogUp - q11EdgeS004G019082F04LogDown) / q11EdgeS004G019082F04LogDown)) + ((q11EdgeS004G019082F04LogK : Rat) * L2.hi))) = q11EdgeS004G019082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082F04LogValue : QI := ⟨((4157916532149 : Rat) / 1099511627776), ((4157916533649 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082F04LogValue_exact : logI q11EdgeS004G019082F04LogArgument = q11EdgeS004G019082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082F04LogArgument q11EdgeS004G019082F04LogK q11EdgeS004G019082F04LogPositive q11EdgeS004G019082F04LogValue q11EdgeS004G019082F04LogK_exact q11EdgeS004G019082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04LogArgument = N3.frac (2305842807995562156300640764329632997561801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (2305842807995562156300640764329632997561801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2305842807995562156300640764329632997561800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F04LogPositive.lo = N3.frac (4157916532149) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082F04LogPositive.hi = N3.frac (4157916533649) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082F04LogValue.lo = N3.frac (4157916532149) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082F04LogValue.hi = N3.frac (4157916533649) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4157916532149 : Int) * 1099511627776 = (4157916532149 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082F04LogPositive.lo = q11EdgeS004G019082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4157916533649 : Int) * 1099511627776 = (4157916533649 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082F04LogPositive.hi = q11EdgeS004G019082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082F04AtanMagnitude : Rat := ((1508375807674949280349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082F04AtanReduced : Rat := ((175057792790000000000 : Rat) / 1508375807674949280349)
def q11EdgeS004G019082F04AtanRatio : Rat := ((175057792790000000000 : Rat) / 1508375807674949280349)
def q11EdgeS004G019082F04AtanDown : Rat := ((63803091287 : Rat) / 549755813888)
def q11EdgeS004G019082F04AtanUp : Rat := ((127606182575 : Rat) / 1099511627776)
def q11EdgeS004G019082F04AtanIndex : Nat := 0
theorem q11EdgeS004G019082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082F04AtanArgument = q11EdgeS004G019082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082F04AtanArgument = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (1508375807674949280349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508375807674949280349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082F04AtanMagnitude = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1508375807674949280349 : Int) * 175057792790000000000 = (1508375807674949280349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082F04AtanArgument = q11EdgeS004G019082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082F04AtanMagnitude = q11EdgeS004G019082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G019082F04AtanMagnitude = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (1508375807674949280349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333318014884949280348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (1508375807674949280349 : Int) = (175057792790000000000 : Int) * 1 * (1508375807674949280349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082F04AtanMagnitude) = N3.frac (175057792790000000000) (1508375807674949280349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082F04AtanReduced = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hInt14 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 1508375807674949280349 = (175057792790000000000 : Int) * 1508375807674949280349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082F04AtanMagnitude) = q11EdgeS004G019082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082F04AtanIndex_exact : atIdx q11EdgeS004G019082F04AtanReduced = q11EdgeS004G019082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G019082F04AtanReduced = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1508375807674949280349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1508375807674949280348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (175057792790000000000 : Int) * 8 < (1 : Int) * 1508375807674949280349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107913465354949280348 rfl
  have hBridge13 : q11EdgeS004G019082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G019082F04AtanIndex]
theorem q11EdgeS004G019082F04AtanRatio_exact : (q11EdgeS004G019082F04AtanReduced - (q11EdgeS004G019082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082F04AtanReduced * ((q11EdgeS004G019082F04AtanIndex : Rat) / 4)) = q11EdgeS004G019082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G019082F04AtanReduced = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G019082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G019082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G019082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 1 - (0 : Int) * 1508375807674949280349) * (1508375807674949280349 : Int) = (175057792790000000000 : Int) * 1508375807674949280349 * 1 := rfl
  have hBridge16 : (q11EdgeS004G019082F04AtanReduced - ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (175057792790000000000) (1508375807674949280349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1508375807674949280349 * 1 := rfl
  have hBridge22 : (q11EdgeS004G019082F04AtanReduced * ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082F04AtanReduced * ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (175057792790000000000 : Int) * 1 * (1508375807674949280349 : Int) = (175057792790000000000 : Int) * 1508375807674949280349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F04AtanReduced - ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F04AtanReduced * ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (175057792790000000000) (1508375807674949280349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082F04AtanRatio = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hInt35 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1508375807674949280349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (175057792790000000000 : Int) * 1508375807674949280349 = (175057792790000000000 : Int) * 1508375807674949280349 := rfl
  have hBridge38 : ((q11EdgeS004G019082F04AtanReduced - ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F04AtanReduced * ((q11EdgeS004G019082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082F04AtanDown_exact : rdn q11EdgeS004G019082F04AtanRatio = q11EdgeS004G019082F04AtanDown := by
  have hBridge1 : q11EdgeS004G019082F04AtanRatio = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hInt2 : 0 < (1508375807674949280349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127606182574 : Int) * 1508375807674949280349 ≤ (175057792790000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032328220635595561674 rfl
  have hInt4 : (175057792790000000000 : Int) * 1099511627776 < ((127606182574 : Int)+1) * 1508375807674949280349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476047587039353718674 rfl
  have hBridge5 : (rdn q11EdgeS004G019082F04AtanRatio) = N3.frac (127606182574) 1099511627776 := root129_rdn_cert (127606182574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127606182574 : Int) * 549755813888 = (63803091287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082F04AtanRatio) = q11EdgeS004G019082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082F04AtanUp_exact : rup q11EdgeS004G019082F04AtanRatio = q11EdgeS004G019082F04AtanUp := by
  have hBridge1 : q11EdgeS004G019082F04AtanRatio = N3.frac (175057792790000000000) (1508375807674949280349) := rfl
  have hInt2 : 0 < (1508375807674949280349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127606182575 : Int)-1) * 1508375807674949280349 < (175057792790000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032328220635595561673 rfl
  have hInt4 : (175057792790000000000 : Int) * 1099511627776 ≤ (127606182575 : Int) * 1508375807674949280349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476047587039353718675 rfl
  have hBridge5 : (rup q11EdgeS004G019082F04AtanRatio) = N3.frac (127606182575) 1099511627776 := root129_rup_cert (127606182575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F04AtanUp = N3.frac (127606182575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127606182575 : Int) * 1099511627776 = (127606182575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082F04AtanRatio) = q11EdgeS004G019082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082F04AtanH0 : Rat := ((8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G019082F04AtanH1 : Rat := ((9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G019082F04AtanH2 : Rat := ((18949484268396371758651511288433113070177804217560728346801776605196144437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G019082F04AtanH3 : Rat := ((8949349662650328308397313933661445855860341039135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G019082F04AtanH4 : Rat := ((3287908493820234932594663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G019082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F04AtanP1 : Rat := ((4070834457777255316369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G019082F04AtanP2 : Rat := ((16571693182626640297126848480089874279344161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G019082F04AtanP3 : Rat := ((67460619631548957715121162691118831450268435991100658739887871409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G019082F04AtanP4 : Rat := ((274621014939114266603319576355288089631980717897523487259971515825538192284588284793921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G019082F04AtanP5 : Rat := ((1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G019082F04AtanP6 : Rat := ((4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G019082F04AtanH6_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 6 0 = q11EdgeS004G019082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082F04AtanH5_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 5 1 = q11EdgeS004G019082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4070834457777255316369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH6)) = q11EdgeS004G019082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 5 0 q11EdgeS004G019082F04AtanH6 q11EdgeS004G019082F04AtanH5 q11EdgeS004G019082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e308920fc5206ce2 : q11EdgeS004G019082F04AtanH4 = N3.frac (3287908493820234932594663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanH4_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 4 2 = q11EdgeS004G019082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH4 = N3.frac (3287908493820234932594663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e308920fc5206ce2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4070834457777255316369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4070834457777255316369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH5) = N3.frac (-4070834457777255316369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4070834457777255316369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3287908493820234932594663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH5)) = N3.frac (3287908493820234932594663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3287908493820234932594663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3287908493820234932594663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH5)) = q11EdgeS004G019082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 4 1 q11EdgeS004G019082F04AtanH5 q11EdgeS004G019082F04AtanH4 q11EdgeS004G019082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee2b8f73536defa5 : q11EdgeS004G019082F04AtanH3 = N3.frac (8949349662650328308397313933661445855860341039135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanH3_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 3 3 = q11EdgeS004G019082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH3 = N3.frac (8949349662650328308397313933661445855860341039135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee2b8f73536defa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH4 = N3.frac (3287908493820234932594663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e308920fc5206ce2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4070834457777255316369 : Int) * (3287908493820234932594663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13384531190661928283997995538650761180105938647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH4) = N3.frac (-13384531190661928283997995538650761180105938647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13384531190661928283997995538650761180105938647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8949349662650328308397313933661445855860341039135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH4)) = N3.frac (8949349662650328308397313933661445855860341039135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8949349662650328308397313933661445855860341039135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8949349662650328308397313933661445855860341039135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH4)) = q11EdgeS004G019082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 3 2 q11EdgeS004G019082F04AtanH4 q11EdgeS004G019082F04AtanH3 q11EdgeS004G019082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd463cb08e1e12ad : q11EdgeS004G019082F04AtanH2 = N3.frac (18949484268396371758651511288433113070177804217560728346801776605196144437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanH2_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 2 4 = q11EdgeS004G019082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH2 = N3.frac (18949484268396371758651511288433113070177804217560728346801776605196144437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd463cb08e1e12ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH3 = N3.frac (8949349662650328308397313933661445855860341039135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee2b8f73536defa5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4070834457777255316369 : Int) * (8949349662650328308397313933661445855860341039135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-36431320981414212023526392359760296803333970659116636821748108635100815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH3) = N3.frac (-36431320981414212023526392359760296803333970659116636821748108635100815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-36431320981414212023526392359760296803333970659116636821748108635100815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18949484268396371758651511288433113070177804217560728346801776605196144437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH3)) = N3.frac (18949484268396371758651511288433113070177804217560728346801776605196144437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18949484268396371758651511288433113070177804217560728346801776605196144437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18949484268396371758651511288433113070177804217560728346801776605196144437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH3)) = q11EdgeS004G019082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 2 3 q11EdgeS004G019082F04AtanH3 q11EdgeS004G019082F04AtanH2 q11EdgeS004G019082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d6a163e37513dc64 : q11EdgeS004G019082F04AtanH1 = N3.frac (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanH1_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 1 5 = q11EdgeS004G019082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH1 = N3.frac (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6a163e37513dc64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH2 = N3.frac (18949484268396371758651511288433113070177804217560728346801776605196144437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd463cb08e1e12ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4070834457777255316369 : Int) * (18949484268396371758651511288433113070177804217560728346801776605196144437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-77140213516895973678962070447640399545167918635102735560379224369912431242291457762679454389253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH2) = N3.frac (-77140213516895973678962070447640399545167918635102735560379224369912431242291457762679454389253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-77140213516895973678962070447640399545167918635102735560379224369912431242291457762679454389253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH2)) = N3.frac (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH2)) = q11EdgeS004G019082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 1 4 q11EdgeS004G019082F04AtanH2 q11EdgeS004G019082F04AtanH1 q11EdgeS004G019082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de4f3a7cf709bc17 : q11EdgeS004G019082F04AtanH0 = N3.frac (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanH0_exact : hsum (-q11EdgeS004G019082F04AtanDown ^ 2) 0 6 = q11EdgeS004G019082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge8 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (-4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F04AtanH0 = N3.frac (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de4f3a7cf709bc17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F04AtanH1 = N3.frac (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d6a163e37513dc64
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4070834457777255316369 : Int) * (9559832546204397562126702267934518555010002875591201753849124904671742972182082898786231523781627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-38916495739669336830966939629377726657166683709275748860635089308335480806680848092347471973959339124239708441154552363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH1) = N3.frac (-38916495739669336830966939629377726657166683709275748860635089308335480806680848092347471973959339124239708441154552363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-38916495739669336830966939629377726657166683709275748860635089308335480806680848092347471973959339124239708441154552363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH1)) = N3.frac (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F04AtanDown ^ 2)) * q11EdgeS004G019082F04AtanH1)) = q11EdgeS004G019082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F04AtanDown ^ 2) 0 5 q11EdgeS004G019082F04AtanH1 q11EdgeS004G019082F04AtanH0 q11EdgeS004G019082F04AtanH1_exact hBridge33
theorem q11EdgeS004G019082F04AtanP0_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c772894ca32b19df : q11EdgeS004G019082F04AtanP1 = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP1_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP1 = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c772894ca32b19df
  have hBridge2 : q11EdgeS004G019082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP0 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4070834457777255316369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4070834457777255316369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP0 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 0 q11EdgeS004G019082F04AtanP0 q11EdgeS004G019082F04AtanP1 q11EdgeS004G019082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0db98f81a287c7a : q11EdgeS004G019082F04AtanP2 = N3.frac (16571693182626640297126848480089874279344161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP2_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP2 = N3.frac (16571693182626640297126848480089874279344161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0db98f81a287c7a
  have hBridge2 : q11EdgeS004G019082F04AtanP1 = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c772894ca32b19df
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4070834457777255316369 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16571693182626640297126848480089874279344161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP1 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (16571693182626640297126848480089874279344161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16571693182626640297126848480089874279344161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16571693182626640297126848480089874279344161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP1 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 1 q11EdgeS004G019082F04AtanP1 q11EdgeS004G019082F04AtanP2 q11EdgeS004G019082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_251844224ed8b651 : q11EdgeS004G019082F04AtanP3 = N3.frac (67460619631548957715121162691118831450268435991100658739887871409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP3_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP3 = N3.frac (67460619631548957715121162691118831450268435991100658739887871409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_251844224ed8b651
  have hBridge2 : q11EdgeS004G019082F04AtanP2 = N3.frac (16571693182626640297126848480089874279344161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0db98f81a287c7a
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16571693182626640297126848480089874279344161 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (67460619631548957715121162691118831450268435991100658739887871409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP2 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (67460619631548957715121162691118831450268435991100658739887871409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67460619631548957715121162691118831450268435991100658739887871409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (67460619631548957715121162691118831450268435991100658739887871409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP2 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 2 q11EdgeS004G019082F04AtanP2 q11EdgeS004G019082F04AtanP3 q11EdgeS004G019082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d4a46d774ee1e87 : q11EdgeS004G019082F04AtanP4 = N3.frac (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP4_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP4 = N3.frac (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d4a46d774ee1e87
  have hBridge2 : q11EdgeS004G019082F04AtanP3 = N3.frac (67460619631548957715121162691118831450268435991100658739887871409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_251844224ed8b651
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67460619631548957715121162691118831450268435991100658739887871409 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP3 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP3 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 3 q11EdgeS004G019082F04AtanP3 q11EdgeS004G019082F04AtanP4 q11EdgeS004G019082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_258ee6876c668de0 : q11EdgeS004G019082F04AtanP5 = N3.frac (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP5_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP5 = N3.frac (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_258ee6876c668de0
  have hBridge2 : q11EdgeS004G019082F04AtanP4 = N3.frac (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6d4a46d774ee1e87
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274621014939114266603319576355288089631980717897523487259971515825538192284588284793921 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP4 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP4 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 4 q11EdgeS004G019082F04AtanP4 q11EdgeS004G019082F04AtanP5 q11EdgeS004G019082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a7bb6fb4b0e55548 : q11EdgeS004G019082F04AtanP6 = N3.frac (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanP6_exact : (q11EdgeS004G019082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G019082F04AtanP6 = N3.frac (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7bb6fb4b0e55548
  have hBridge2 : q11EdgeS004G019082F04AtanP5 = N3.frac (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_258ee6876c668de0
  have hBridge3 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63803091287 : Int) * (63803091287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4070834457777255316369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F04AtanDown ^ 2) = (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanDown) := pow_two q11EdgeS004G019082F04AtanDown
  have hBridge10 : (q11EdgeS004G019082F04AtanDown ^ 2) = N3.frac (4070834457777255316369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1117936690443908757397154816571153797781212051629878008574239922072978975204500717651472773116307138822992849 : Int) * (4070834457777255316369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F04AtanP5 * (q11EdgeS004G019082F04AtanDown ^ 2)) = N3.frac (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F04AtanP5 * (q11EdgeS004G019082F04AtanDown ^ 2)) = q11EdgeS004G019082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F04AtanDown ^ 2) 5 q11EdgeS004G019082F04AtanP5 q11EdgeS004G019082F04AtanP6 q11EdgeS004G019082F04AtanP5_exact hBridge19
def q11EdgeS004G019082F04AtanSeries : QI := ⟨((167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Rat) / (3465 * 2 ^ 507)), ((167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G019082F04AtanShifted : QI := ⟨((167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Rat) / (3465 * 2 ^ 507)), ((167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS004G019082F04AtanPositive : QI := ⟨((40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Rat) / (66089630126953125 * 2 ^ 507)), ((40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS004G019082F04AtanValue : QI := ⟨((1600070977941 : Rat) / 1099511627776), ((1600070977943 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9fa1ef81680853cc : q11EdgeS004G019082F04AtanSeries.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9b9d25468f6a4d8 : q11EdgeS004G019082F04AtanSeries.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanSeries_exact : atser q11EdgeS004G019082F04AtanRatio = q11EdgeS004G019082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082F04AtanRatio q11EdgeS004G019082F04AtanDown q11EdgeS004G019082F04AtanUp q11EdgeS004G019082F04AtanH0 q11EdgeS004G019082F04AtanP6 q11EdgeS004G019082F04AtanSeries
    q11EdgeS004G019082F04AtanDown_exact q11EdgeS004G019082F04AtanUp_exact q11EdgeS004G019082F04AtanH0_exact q11EdgeS004G019082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04AtanDown = N3.frac (63803091287) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082F04AtanUp = N3.frac (127606182575) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082F04AtanH0 = N3.frac (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de4f3a7cf709bc17
  have hBridge7 : q11EdgeS004G019082F04AtanP6 = N3.frac (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a7bb6fb4b0e55548
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (63803091287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63803091287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63803091287 : Int) * (8698872398372770373284032992978470070757316296909141704223578456017195779240540577094880212709319553381038114689284963797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (555014949727342498381730223030525155950126400914826764099395729687071656744635309971612303471822693060024444326346824185896481136739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) = N3.frac (555014949727342498381730223030525155950126400914826764099395729687071656744635309971612303471822693060024444326346824185896481136739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63803091287 : Int) * (4550935201072528631387884581341062708188652475892362231444413711006924226153573322575703093370089382263026776792636502140919645281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (290363734075252244576362373449123600852152036336878954238918949869569223090368271581545482434500097331877336084625959815505467065995301766647 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) = N3.frac (290363734075252244576362373449123600852152036336878954238918949869569223090368271581545482434500097331877336084625959815505467065995301766647) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (290363734075252244576362373449123600852152036336878954238918949869569223090368271581545482434500097331877336084625959815505467065995301766647 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22335671851942480352027874880701815450165541256682996479916842297659171006951405506272729418038469025529025852663535370423497466615023212819 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat)) = N3.frac (22335671851942480352027874880701815450165541256682996479916842297659171006951405506272729418038469025529025852663535370423497466615023212819) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((555014949727342498381730223030525155950126400914826764099395729687071656744635309971612303471822693060024444326346824185896481136739 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (22335671851942480352027874880701815450165541256682996479916842297659171006951405506272729418038469025529025852663535370423497466615023212819 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) - ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat))) = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((555014949727342498381730223030525155950126400914826764099395729687071656744635309971612303471822693060024444326346824185896481136739 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (22335671851942480352027874880701815450165541256682996479916842297659171006951405506272729418038469025529025852663535370423497466615023212819 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (167742975749452327365503397356506098078064996227067524237977171478047629994321920436292715244463087711436671206099697183942296322796846951502097577133367851 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) + ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat))) = N3.frac (167742975749452327365503397356506098078064996227067524237977171478047629994321920436292715244463087711436671206099697183942296322796846951502097577133367851) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((127606182575 : Int) * 549755813888 - (63803091287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G019082F04AtanUp - q11EdgeS004G019082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((167742975749452327365503397356506098078064996227067524237977171478047629994321920436292715244463087711436671206099697183942296322796846951502097577133367851 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) + ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F04AtanUp - q11EdgeS004G019082F04AtanDown)) = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082F04AtanSeries.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fa1ef81680853cc
  have hBridge52 : q11EdgeS004G019082F04AtanSeries.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9b9d25468f6a4d8
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) - ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat))) = q11EdgeS004G019082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanH0) + ((q11EdgeS004G019082F04AtanDown * q11EdgeS004G019082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F04AtanUp - q11EdgeS004G019082F04AtanDown)) = q11EdgeS004G019082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8379062d999bff0 : q11EdgeS004G019082F04AtanShifted.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa639f59c2ef42da : q11EdgeS004G019082F04AtanShifted.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanShifted_exact : atanS q11EdgeS004G019082F04AtanReduced = q11EdgeS004G019082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082F04AtanReduced q11EdgeS004G019082F04AtanRatio q11EdgeS004G019082F04AtanIndex q11EdgeS004G019082F04AtanSeries q11EdgeS004G019082F04AtanShifted
    q11EdgeS004G019082F04AtanIndex_exact q11EdgeS004G019082F04AtanRatio_exact q11EdgeS004G019082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04AtanSeries.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fa1ef81680853cc
  have hBridge5 : q11EdgeS004G019082F04AtanSeries.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9b9d25468f6a4d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G019082F04AtanSeries.lo) = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G019082F04AtanSeries.hi) = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G019082F04AtanShifted.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8379062d999bff0
  have hBridge17 : q11EdgeS004G019082F04AtanShifted.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa639f59c2ef42da
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G019082F04AtanSeries.lo) = q11EdgeS004G019082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G019082F04AtanSeries.hi) = q11EdgeS004G019082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G019082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26d256ab4a237104 : q11EdgeS004G019082F04AtanPositive.lo = N3.frac (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_321bbd92f6c3eda9 : q11EdgeS004G019082F04AtanPositive.hi = N3.frac (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F04AtanPositive_exact : atanP q11EdgeS004G019082F04AtanMagnitude = q11EdgeS004G019082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082F04AtanMagnitude q11EdgeS004G019082F04AtanReduced q11EdgeS004G019082F04AtanShifted q11EdgeS004G019082F04AtanPositive
    q11EdgeS004G019082F04AtanReduced_exact q11EdgeS004G019082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04AtanMagnitude = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (1508375807674949280349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333318014884949280348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082F04AtanShifted.lo = N3.frac (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8379062d999bff0
  have hBridge24 : q11EdgeS004G019082F04AtanShifted.hi = N3.frac (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa639f59c2ef42da
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (167742975750772744690557708035429100324309298137396978896709364475817036594065806309707081439985165427148951440483095660057490896567931819144765290583843371 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F04AtanShifted.hi) = N3.frac (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (167742975749297541159569435967666544905141732645997877037068358312441806277199142381214542004304617696569664615752781034783338022679812114058455466268532181 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F04AtanShifted.lo) = N3.frac (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082F04AtanPositive.lo = N3.frac (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d256ab4a237104
  have hBridge46 : q11EdgeS004G019082F04AtanPositive.hi = N3.frac (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_321bbd92f6c3eda9
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F04AtanShifted.hi) = q11EdgeS004G019082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F04AtanShifted.lo) = q11EdgeS004G019082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082F04AtanValue_exact : atanI q11EdgeS004G019082F04AtanArgument = q11EdgeS004G019082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082F04AtanArgument q11EdgeS004G019082F04AtanMagnitude q11EdgeS004G019082F04AtanPositive q11EdgeS004G019082F04AtanValue
    q11EdgeS004G019082F04AtanMagnitude_exact q11EdgeS004G019082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04AtanArgument = N3.frac (1508375807674949280349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (1508375807674949280349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508375807674949280349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F04AtanPositive.lo = N3.frac (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26d256ab4a237104
  have hBridge10 : q11EdgeS004G019082F04AtanPositive.hi = N3.frac (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_321bbd92f6c3eda9
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1600070977941 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1319903723124685178269587819201410893881575055061509662388795911102901171807412561645748871216213501090396570918612462885462243173921843440692184862017364784712559624192 rfl
  have hInt13 : (40297726451682150018234472479023759872221804583691384635982718306255822521552397850202154826143776320457473121864570789725004363622040335541080884720783475260603533902017 : Int) * 1099511627776 < ((1600070977941 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26371254617598292310977732247955891504630789909633850434192269983557996300219436395069414385398185679885732238900712844846319480291636962540224192328382635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS004G019082F04AtanPositive.lo) = N3.frac (1600070977941) 1099511627776 := root129_rdn_cert (1600070977941 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1600070977943 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4566005888826628034602455015663723669984278708031700357132580869949205280339029866120326569269822141990971742505212634373340185151228450166527028168059016168480067026943 rfl
  have hInt17 : (40297726451710287292752434802781561684014346372995812464573047124857055637588332505704140867071425895185264461385449384775281295091183190585566930795297227962077940006719 : Int) * 1099511627776 ≤ (1600070977943 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23125152451896349454644865051493578728528086256663659739448485024711692191687819090594836687344577038985157067314112673358441538314330355814389349022340983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS004G019082F04AtanPositive.hi) = N3.frac (1600070977943) 1099511627776 := root129_rup_cert (1600070977943 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082F04AtanValue.lo = N3.frac (1600070977941) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082F04AtanValue.hi = N3.frac (1600070977943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600070977941 : Int) * 1099511627776 = (1600070977941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082F04AtanPositive.lo) = q11EdgeS004G019082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600070977943 : Int) * 1099511627776 = (1600070977943 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082F04AtanPositive.hi) = q11EdgeS004G019082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082F04 : EV := ⟨⟨((7667253883369 : Rat) / 1099511627776), ((7667253888307 : Rat) / 1099511627776)⟩, ⟨((4157916532149 : Rat) / 2199023255552), ((4157916533649 : Rat) / 2199023255552)⟩, ⟨((1600070977941 : Rat) / 1099511627776), ((1600070977943 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082F04AtU_exact : edge q11EdgeS004G019082F04U q11EdgeS004G019082Y = q11EdgeS004G019082F04 := by
  refine q11Edge082_exact q11EdgeS004G019082F04U q11EdgeS004G019082Y q11EdgeS004G019082F04LogArgument q11EdgeS004G019082F04AtanArgument q11EdgeS004G019082F04LogValue q11EdgeS004G019082F04AtanValue q11EdgeS004G019082F04
    q11EdgeS004G019082F04LogArgument_exact q11EdgeS004G019082F04AtanArgument_exact q11EdgeS004G019082F04LogValue_exact q11EdgeS004G019082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F04U = N3.frac (1508375807674949280349) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (1508375807674949280349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508375807674949280349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082F04LogValue.lo = N3.frac (4157916532149) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082F04LogValue.hi = N3.frac (4157916533649) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4157916532149 : Int) * (2199023255552 : Int) = (4157916532149 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) = N3.frac (4157916532149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4157916533649 : Int) * (2199023255552 : Int) = (4157916533649 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) = N3.frac (4157916533649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082F04AtanValue.lo = N3.frac (1600070977941) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082F04AtanValue.hi = N3.frac (1600070977943) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4157916532149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1958893276597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) - (1 : Rat)) = N3.frac (1958893276597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1508375807674949280349 : Int) * (1958893276597 : Int) * (504057406814197377872439541760000 : Int) = (2954747228236027696098639753692353 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) - (1 : Rat))) = N3.frac (2954747228236027696098639753692353) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1600070977941 : Int) * (393794849073591701462843392 : Int) = (437663896415137873195921875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.lo) = N3.frac (437663896415137873195921875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2954747228236027696098639753692353 : Int) * 393794849073591701462843392 + (437663896415137873195921875 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (3514957015647404173789419753692353 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.lo)) = N3.frac (3514957015647404173789419753692353) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4157916533649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1958893278097 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) - (1 : Rat)) = N3.frac (1958893278097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1508375807674949280349 : Int) * (1958893278097 : Int) * (504057406814197377872439541760000 : Int) = (2954747230498591407611063674215853 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) - (1 : Rat))) = N3.frac (2954747230498591407611063674215853) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1600070977943 : Int) * (393794849073591701462843392 : Int) = (437663896415684928798390625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.hi) = N3.frac (437663896415684928798390625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2954747230498591407611063674215853 : Int) * 393794849073591701462843392 + (437663896415684928798390625 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (3514957017910668116473003674215853 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.hi)) = N3.frac (3514957017910668116473003674215853) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7667253883369 : Int) * 504057406814197377872439541760000 ≤ (3514957015647404173789419753692353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85777456862119951777188364156928 rfl
  have hInt80 : (3514957015647404173789419753692353 : Int) * 1099511627776 < ((7667253883369 : Int)+1) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418279949952077426095251177603071 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.lo))) = N3.frac (7667253883369) 1099511627776 := root129_rdn_cert (7667253883369 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7667253888307 : Int)-1) * 504057406814197377872439541760000 < (3514957017910668116473003674215853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39381721924587563836469755772927 rfl
  have hInt84 : (3514957017910668116473003674215853 : Int) * 1099511627776 ≤ (7667253888307 : Int) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464675684889609814035969785987072 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.hi))) = N3.frac (7667253888307) 1099511627776 := root129_rup_cert (7667253888307 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082F04.g.lo = N3.frac (7667253883369) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7667253883369 : Int) * 1099511627776 = (7667253883369 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.lo))) = q11EdgeS004G019082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082F04.g.hi = N3.frac (7667253888307) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7667253888307 : Int) * 1099511627776 = (7667253888307 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F04AtanValue.hi))) = q11EdgeS004G019082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082F04.l.lo = N3.frac (4157916532149) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4157916532149 : Int) * 2199023255552 = (4157916532149 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.lo) = q11EdgeS004G019082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082F04.l.hi = N3.frac (4157916533649) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4157916533649 : Int) * 2199023255552 = (4157916533649 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F04LogValue.hi) = q11EdgeS004G019082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082F04.a.lo = N3.frac (1600070977941) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1600070977941 : Int) * 1099511627776 = (1600070977941 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082F04AtanValue.lo = q11EdgeS004G019082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082F04.a.hi = N3.frac (1600070977943) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1600070977943 : Int) * 1099511627776 = (1600070977943 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082F04AtanValue.hi = q11EdgeS004G019082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082F04_exact : edge (q11EdgeS004G019082X + frequencyEdge 4) q11EdgeS004G019082Y = q11EdgeS004G019082F04 := by
  rw [q11EdgeS004G019082F04U_exact]
  exact q11EdgeS004G019082F04AtU_exact

end Li2Lean.P0.Q11Data
end
