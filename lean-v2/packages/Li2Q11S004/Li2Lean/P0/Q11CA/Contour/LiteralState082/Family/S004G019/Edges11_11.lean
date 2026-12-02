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
def q11EdgeS004G019082F02U : Rat := ((1049938266788035270349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082F02LogArgument : Rat := ((1133015594882370103199240136982021518581801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082F02AtanArgument : Rat := ((1049938266788035270349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082F02U_exact : q11EdgeS004G019082X + frequencyEdge 2 = q11EdgeS004G019082F02U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 2 + (5 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (1049938266788035270349 : Int) * 229218770443457005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G019082X + frequencyEdge 2) = N3.frac (1049938266788035270349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082F02U = N3.frac (1049938266788035270349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1049938266788035270349 : Int) * 229218770443457005000 = (1049938266788035270349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X + frequencyEdge 2) = q11EdgeS004G019082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082F02LogArgument_exact : q11EdgeS004G019082F02U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082F02LogArgument := by
  have hBridge1 : q11EdgeS004G019082F02U = N3.frac (1049938266788035270349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1049938266788035270349 : Int) * (1049938266788035270349 : Int) * (52541244723610238664621815283570025000000 : Int) = (1102370364065863527215140136982021518581801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082F02U * q11EdgeS004G019082F02U) = N3.frac (1102370364065863527215140136982021518581801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02U ^ 2) = (q11EdgeS004G019082F02U * q11EdgeS004G019082F02U) := pow_two q11EdgeS004G019082F02U
  have hBridge8 : (q11EdgeS004G019082F02U ^ 2) = N3.frac (1102370364065863527215140136982021518581801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1102370364065863527215140136982021518581801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082F02U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082F02LogArgument = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 = (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082F02U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082F02AtanArgument_exact : q11EdgeS004G019082F02U / q11EdgeS004G019082Y = q11EdgeS004G019082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G019082F02U = N3.frac (1049938266788035270349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1049938266788035270349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (1049938266788035270349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082F02U / q11EdgeS004G019082Y) = N3.frac (1049938266788035270349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082F02AtanArgument = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1049938266788035270349 : Int) * 175057792790000000000 = (1049938266788035270349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082F02U / q11EdgeS004G019082Y) = q11EdgeS004G019082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082F02LogK : Int := 5
def q11EdgeS004G019082F02LogDown : Rat := ((740943988133 : Rat) / 1099511627776)
def q11EdgeS004G019082F02LogUp : Rat := ((370471994067 : Rat) / 549755813888)
def q11EdgeS004G019082F02LogY : Rat := ((-358567639643 : Rat) / 1840455615909)
theorem q11EdgeS004G019082F02LogK_exact : logRed q11EdgeS004G019082F02LogArgument = q11EdgeS004G019082F02LogK := by
  have hBridge1 : q11EdgeS004G019082F02LogArgument = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25811722257882593454871825189237509341799 : Int) * 1133015594882370103199240136982021518581801 + (556611934163250213765853140230077316893738 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082F02LogArgument.num = (1133015594882370103199240136982021518581801 : Int) ∧ q11EdgeS004G019082F02LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-25811722257882593454871825189237509341799) (556611934163250213765853140230077316893738) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1133015594882370103199240136982021518581801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1133015594882370103199240136982021518581801 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1133015594882370103199240136982021518581801 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840659915577763818633949044537120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1133015594882370103199240136982021518581801 : Int) * 1 * (840659915577763818633949044537120400000000 : Int) = (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082F02LogArgument / pow2z (4 : Int)) = N3.frac (1133015594882370103199240136982021518581801) (840659915577763818633949044537120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (840659915577763818633949044537120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840659915577763818633949044537120399999999 rfl
  have hInt41 : (4 : Int) * 840659915577763818633949044537120400000000 < (1133015594882370103199240136982021518581801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36407122336055035061924232797582955745402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G019082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G019082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1133015594882370103199240136982021518581801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G019082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G019082F02LogDown_exact : rdn (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK) = q11EdgeS004G019082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogArgument = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1133015594882370103199240136982021518581801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK) = N3.frac (1133015594882370103199240136982021518581801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1681319831155527637267898089074240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (740943988133 : Int) * 1681319831155527637267898089074240800000000 ≤ (1133015594882370103199240136982021518581801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228894068294618006538043671751022119704576 rfl
  have hInt18 : (1133015594882370103199240136982021518581801 : Int) * 1099511627776 < ((740943988133 : Int)+1) * 1681319831155527637267898089074240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452425762860909630729854417323218680295423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK)) = N3.frac (740943988133) 1099511627776 := root129_rdn_cert (740943988133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F02LogDown = N3.frac (740943988133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740943988133 : Int) * 1099511627776 = (740943988133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK)) = q11EdgeS004G019082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F02LogUp_exact : rup (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK) = q11EdgeS004G019082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G019082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogArgument = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1681319831155527637267898089074240800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1133015594882370103199240136982021518581801 : Int) * 1 * (1681319831155527637267898089074240800000000 : Int) = (1133015594882370103199240136982021518581801 : Int) * 52541244723610238664621815283570025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK) = N3.frac (1133015594882370103199240136982021518581801) (1681319831155527637267898089074240800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1681319831155527637267898089074240800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((740943988134 : Int)-1) * 1681319831155527637267898089074240800000000 < (1133015594882370103199240136982021518581801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228894068294618006538043671751022119704575 rfl
  have hInt18 : (1133015594882370103199240136982021518581801 : Int) * 1099511627776 ≤ (740943988134 : Int) * 1681319831155527637267898089074240800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452425762860909630729854417323218680295424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK)) = N3.frac (740943988134) 1099511627776 := root129_rup_cert (740943988134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F02LogUp = N3.frac (370471994067) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (740943988134 : Int) * 549755813888 = (370471994067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082F02LogArgument / pow2z q11EdgeS004G019082F02LogK)) = q11EdgeS004G019082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F02LogY_exact : logCoordinate q11EdgeS004G019082F02LogDown = q11EdgeS004G019082F02LogY := by
  have hBridge1 : q11EdgeS004G019082F02LogDown = N3.frac (740943988133) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740943988133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-358567639643 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082F02LogDown - (1 : Rat)) = N3.frac (-358567639643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((740943988133 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1840455615909 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082F02LogDown + (1 : Rat)) = N3.frac (1840455615909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-358567639643 : Int) * 1099511627776 * (1840455615909 : Int) = (-358567639643 : Int) * 1099511627776 * (1840455615909 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082F02LogDown - (1 : Rat)) / (q11EdgeS004G019082F02LogDown + (1 : Rat))) = N3.frac (-358567639643) (1840455615909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082F02LogDown = ((q11EdgeS004G019082F02LogDown - (1 : Rat)) / (q11EdgeS004G019082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082F02LogDown = N3.frac (-358567639643) (1840455615909) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt23 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-358567639643 : Int) * 1840455615909 = (-358567639643 : Int) * 1840455615909 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082F02LogDown = q11EdgeS004G019082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082F02LogH0 : Rat := ((19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708 : Rat) / 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265)
def q11EdgeS004G019082F02LogH1 : Rat := ((1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707 : Rat) / 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065)
def q11EdgeS004G019082F02LogH2 : Rat := ((341795992838132683281302767107808957349225062490418292309359993288474545248 : Rat) / 1662533141079671092101154545088896280105790011129640934853619324685177452865)
def q11EdgeS004G019082F02LogH3 : Rat := ((14450198763416290653353231745159223543721940660815 : Rat) / 98163403988414888581785287167409524080312961509333)
def q11EdgeS004G019082F02LogH4 : Rat := ((474286202286828550856372 : Rat) / 4140005068382304652539899)
def q11EdgeS004G019082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F02LogP1 : Rat := ((128570752199152305167449 : Rat) / 3387276874130976533896281)
def q11EdgeS004G019082F02LogP2 : Rat := ((16530438321055827315486448356804733667929167601 : Rat) / 11473644622022519444624254344242671645750865630961)
def q11EdgeS004G019082F02LogP3 : Rat := ((2125330889119840049000837321027114539517386796972400104431541490619849 : Rat) / 38864411090174129425741275080000172781693792467965632243331360836796356041)
def q11EdgeS004G019082F02LogP4 : Rat := ((273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201 : Rat) / 131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521)
def q11EdgeS004G019082F02LogP5 : Rat := ((35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249 : Rat) / 445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401)
def q11EdgeS004G019082F02LogP6 : Rat := ((4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801 : Rat) / 1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681)
theorem q11EdgeS004G019082F02LogH6_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 6 0 = q11EdgeS004G019082F02LogH6 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082F02LogH5_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 5 1 = q11EdgeS004G019082F02LogH5 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3387276874130976533896281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH6)) = q11EdgeS004G019082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 5 0 q11EdgeS004G019082F02LogH6 q11EdgeS004G019082F02LogH5 q11EdgeS004G019082F02LogH6_exact hBridge32
theorem q11EdgeS004G019082F02LogH4_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 4 2 = q11EdgeS004G019082F02LogH4 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH4 = N3.frac (474286202286828550856372) (4140005068382304652539899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37260045615440741872859091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (1 : Int) * (37260045615440741872859091 : Int) = (128570752199152305167449 : Int) * 3387276874130976533896281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH5) = N3.frac (128570752199152305167449) (37260045615440741872859091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37260045615440741872859091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4140005068382304652539899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37260045615440741872859091 + (128570752199152305167449 : Int) * 9) * (4140005068382304652539899 : Int) = (474286202286828550856372 : Int) * 9 * 37260045615440741872859091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH5)) = N3.frac (474286202286828550856372) (4140005068382304652539899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4140005068382304652539899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4140005068382304652539899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (474286202286828550856372 : Int) * 4140005068382304652539899 = (474286202286828550856372 : Int) * 4140005068382304652539899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH5)) = q11EdgeS004G019082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 4 1 q11EdgeS004G019082F02LogH5 q11EdgeS004G019082F02LogH4 q11EdgeS004G019082F02LogH5_exact hBridge32
theorem q11EdgeS004G019082F02LogH3_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 3 3 = q11EdgeS004G019082F02LogH3 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH3 = N3.frac (14450198763416290653353231745159223543721940660815) (98163403988414888581785287167409524080312961509333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH4 = N3.frac (474286202286828550856372) (4140005068382304652539899) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4140005068382304652539899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14023343426916412654540755309629932011473280215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (474286202286828550856372 : Int) * (14023343426916412654540755309629932011473280215619 : Int) = (60979333785696856973210919361327361749808635028 : Int) * 3387276874130976533896281 * 4140005068382304652539899 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH4) = N3.frac (60979333785696856973210919361327361749808635028) (14023343426916412654540755309629932011473280215619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14023343426916412654540755309629932011473280215619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98163403988414888581785287167409524080312961509333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14023343426916412654540755309629932011473280215619 + (60979333785696856973210919361327361749808635028 : Int) * 7) * (98163403988414888581785287167409524080312961509333 : Int) = (14450198763416290653353231745159223543721940660815 : Int) * 7 * 14023343426916412654540755309629932011473280215619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH4)) = N3.frac (14450198763416290653353231745159223543721940660815) (98163403988414888581785287167409524080312961509333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98163403988414888581785287167409524080312961509333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98163403988414888581785287167409524080312961509333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14450198763416290653353231745159223543721940660815 : Int) * 98163403988414888581785287167409524080312961509333 = (14450198763416290653353231745159223543721940660815 : Int) * 98163403988414888581785287167409524080312961509333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH4)) = q11EdgeS004G019082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 3 2 q11EdgeS004G019082F02LogH4 q11EdgeS004G019082F02LogH3 q11EdgeS004G019082F02LogH4_exact hBridge32
theorem q11EdgeS004G019082F02LogH2_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 2 4 = q11EdgeS004G019082F02LogH2 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH2 = N3.frac (341795992838132683281302767107808957349225062490418292309359993288474545248) (1662533141079671092101154545088896280105790011129640934853619324685177452865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH3 = N3.frac (14450198763416290653353231745159223543721940660815) (98163403988414888581785287167409524080312961509333) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98163403988414888581785287167409524080312961509333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332506628215934218420230909017779256021158002225928186970723864937035490573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (14450198763416290653353231745159223543721940660815 : Int) * (332506628215934218420230909017779256021158002225928186970723864937035490573 : Int) = (1857872924439692972214371618005940265613412052898021067727225670287810935 : Int) * 3387276874130976533896281 * 98163403988414888581785287167409524080312961509333 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH3) = N3.frac (1857872924439692972214371618005940265613412052898021067727225670287810935) (332506628215934218420230909017779256021158002225928186970723864937035490573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332506628215934218420230909017779256021158002225928186970723864937035490573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1662533141079671092101154545088896280105790011129640934853619324685177452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332506628215934218420230909017779256021158002225928186970723864937035490573 + (1857872924439692972214371618005940265613412052898021067727225670287810935 : Int) * 5) * (1662533141079671092101154545088896280105790011129640934853619324685177452865 : Int) = (341795992838132683281302767107808957349225062490418292309359993288474545248 : Int) * 5 * 332506628215934218420230909017779256021158002225928186970723864937035490573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH3)) = N3.frac (341795992838132683281302767107808957349225062490418292309359993288474545248) (1662533141079671092101154545088896280105790011129640934853619324685177452865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1662533141079671092101154545088896280105790011129640934853619324685177452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1662533141079671092101154545088896280105790011129640934853619324685177452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341795992838132683281302767107808957349225062490418292309359993288474545248 : Int) * 1662533141079671092101154545088896280105790011129640934853619324685177452865 = (341795992838132683281302767107808957349225062490418292309359993288474545248 : Int) * 1662533141079671092101154545088896280105790011129640934853619324685177452865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH3)) = q11EdgeS004G019082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 2 3 q11EdgeS004G019082F02LogH3 q11EdgeS004G019082F02LogH2 q11EdgeS004G019082F02LogH3_exact hBridge32
theorem q11EdgeS004G019082F02LogH1_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 1 5 = q11EdgeS004G019082F02LogH1 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH1 = N3.frac (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707) (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH2 = N3.frac (341795992838132683281302767107808957349225062490418292309359993288474545248) (1662533141079671092101154545088896280105790011129640934853619324685177452865) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1662533141079671092101154545088896280105790011129640934853619324685177452865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (341795992838132683281302767107808957349225062490418292309359993288474545248 : Int) * (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) = (43944967897854793235965937282790751873894997306820435894676461792344993582487643632127770767232352 : Int) * 3387276874130976533896281 * 1662533141079671092101154545088896280105790011129640934853619324685177452865 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH2) = N3.frac (43944967897854793235965937282790751873894997306820435894676461792344993582487643632127770767232352) (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 + (43944967897854793235965937282790751873894997306820435894676461792344993582487643632127770767232352 : Int) * 3) * (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) = (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707 : Int) * 3 * 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH2)) = N3.frac (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707) (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707 : Int) * 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 = (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707 : Int) * 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH2)) = q11EdgeS004G019082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 1 4 q11EdgeS004G019082F02LogH2 q11EdgeS004G019082F02LogH1 q11EdgeS004G019082F02LogH2_exact hBridge32
theorem q11EdgeS004G019082F02LogH0_exact : hsum (q11EdgeS004G019082F02LogY ^ 2) 0 6 = q11EdgeS004G019082F02LogH0 := by
  have hBridge1 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt2 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge6 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge8 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F02LogH0 = N3.frac (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708) (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F02LogH1 = N3.frac (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707) (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065) := rfl
  have hInt19 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (128570752199152305167449 : Int) * (1921098321649688829938258244590580831040368159503923652650241353076641841934635038706855820659330707 : Int) * (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) = (246997056263029532641014901954086791543444435213228447562520983656648791236363490584148387500094543399078294369913902556443 : Int) * 3387276874130976533896281 * 5631460061255502110106876921923370237499419486591309650266694673852890545056442185224184149676295065 := rfl
  have hBridge23 : ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH1) = N3.frac (246997056263029532641014901954086791543444435213228447562520983656648791236363490584148387500094543399078294369913902556443) (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 + (246997056263029532641014901954086791543444435213228447562520983656648791236363490584148387500094543399078294369913902556443 : Int) * 1) * (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) = (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708 : Int) * 1 * 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH1)) = N3.frac (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708) (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708 : Int) * 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 = (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708 : Int) * 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F02LogY ^ 2) * q11EdgeS004G019082F02LogH1)) = q11EdgeS004G019082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 0 5 q11EdgeS004G019082F02LogH1 q11EdgeS004G019082F02LogH0 q11EdgeS004G019082F02LogH1_exact hBridge32
theorem q11EdgeS004G019082F02LogP0_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F02LogP0 := by
  have hBridge1 : q11EdgeS004G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082F02LogP1_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F02LogP1 := by
  have hBridge1 : q11EdgeS004G019082F02LogP1 = N3.frac (128570752199152305167449) (3387276874130976533896281) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (128570752199152305167449 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP0 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128570752199152305167449 : Int) * 3387276874130976533896281 = (128570752199152305167449 : Int) * 3387276874130976533896281 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP0 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 0 q11EdgeS004G019082F02LogP0 q11EdgeS004G019082F02LogP1 q11EdgeS004G019082F02LogP0_exact hBridge19
theorem q11EdgeS004G019082F02LogP2_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F02LogP2 := by
  have hBridge1 : q11EdgeS004G019082F02LogP2 = N3.frac (16530438321055827315486448356804733667929167601) (11473644622022519444624254344242671645750865630961) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP1 = N3.frac (128570752199152305167449) (3387276874130976533896281) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11473644622022519444624254344242671645750865630961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128570752199152305167449 : Int) * (128570752199152305167449 : Int) * (11473644622022519444624254344242671645750865630961 : Int) = (16530438321055827315486448356804733667929167601 : Int) * 3387276874130976533896281 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP1 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (16530438321055827315486448356804733667929167601) (11473644622022519444624254344242671645750865630961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11473644622022519444624254344242671645750865630961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11473644622022519444624254344242671645750865630961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16530438321055827315486448356804733667929167601 : Int) * 11473644622022519444624254344242671645750865630961 = (16530438321055827315486448356804733667929167601 : Int) * 11473644622022519444624254344242671645750865630961 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP1 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 1 q11EdgeS004G019082F02LogP1 q11EdgeS004G019082F02LogP2 q11EdgeS004G019082F02LogP1_exact hBridge19
theorem q11EdgeS004G019082F02LogP3_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F02LogP3 := by
  have hBridge1 : q11EdgeS004G019082F02LogP3 = N3.frac (2125330889119840049000837321027114539517386796972400104431541490619849) (38864411090174129425741275080000172781693792467965632243331360836796356041) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP2 = N3.frac (16530438321055827315486448356804733667929167601) (11473644622022519444624254344242671645750865630961) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (11473644622022519444624254344242671645750865630961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38864411090174129425741275080000172781693792467965632243331360836796356041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16530438321055827315486448356804733667929167601 : Int) * (128570752199152305167449 : Int) * (38864411090174129425741275080000172781693792467965632243331360836796356041 : Int) = (2125330889119840049000837321027114539517386796972400104431541490619849 : Int) * 11473644622022519444624254344242671645750865630961 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP2 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (2125330889119840049000837321027114539517386796972400104431541490619849) (38864411090174129425741275080000172781693792467965632243331360836796356041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38864411090174129425741275080000172781693792467965632243331360836796356041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38864411090174129425741275080000172781693792467965632243331360836796356041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2125330889119840049000837321027114539517386796972400104431541490619849 : Int) * 38864411090174129425741275080000172781693792467965632243331360836796356041 = (2125330889119840049000837321027114539517386796972400104431541490619849 : Int) * 38864411090174129425741275080000172781693792467965632243331360836796356041 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP2 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 2 q11EdgeS004G019082F02LogP2 q11EdgeS004G019082F02LogP3 q11EdgeS004G019082F02LogP2_exact hBridge19
theorem q11EdgeS004G019082F02LogP4_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F02LogP4 := by
  have hBridge1 : q11EdgeS004G019082F02LogP4 = N3.frac (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201) (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP3 = N3.frac (2125330889119840049000837321027114539517386796972400104431541490619849) (38864411090174129425741275080000172781693792467965632243331360836796356041) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (38864411090174129425741275080000172781693792467965632243331360836796356041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2125330889119840049000837321027114539517386796972400104431541490619849 : Int) * (128570752199152305167449 : Int) * (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 : Int) = (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201 : Int) * 38864411090174129425741275080000172781693792467965632243331360836796356041 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP3 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201) (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201 : Int) * 131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 = (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201 : Int) * 131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP3 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 3 q11EdgeS004G019082F02LogP3 q11EdgeS004G019082F02LogP4 q11EdgeS004G019082F02LogP3_exact hBridge19
theorem q11EdgeS004G019082F02LogP5_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F02LogP5 := by
  have hBridge1 : q11EdgeS004G019082F02LogP5 = N3.frac (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249) (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP4 = N3.frac (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201) (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273255391086230999031554602036179324513600174174183275392909225914208559703483998164748095201 : Int) * (128570752199152305167449 : Int) * (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 : Int) = (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249 : Int) * 131644520912466283093407512460546317240246169816420225590650005362794843910410336797448460641783521 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP4 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249) (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249 : Int) * 445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 = (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249 : Int) * 445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP4 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 4 q11EdgeS004G019082F02LogP4 q11EdgeS004G019082F02LogP5 q11EdgeS004G019082F02LogP4_exact hBridge19
theorem q11EdgeS004G019082F02LogP6_exact : (q11EdgeS004G019082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F02LogP6 := by
  have hBridge1 : q11EdgeS004G019082F02LogP6 = N3.frac (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801) (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681) := rfl
  have hBridge2 : q11EdgeS004G019082F02LogP5 = N3.frac (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249) (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401) := rfl
  have hBridge3 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hInt4 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge8 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge10 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge9.trans hBridge8
  have hInt11 : (445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35132651174430257425453946114437468245263201047488392948757340995768150283761458549795546369474206064327492098312249 : Int) * (128570752199152305167449 : Int) * (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 : Int) = (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801 : Int) * 445916441292848762082587761902392601609232387679933540760560798741543105915636314986781226954771128493795018269591068985401 * 3387276874130976533896281 := rfl
  have hBridge15 : (q11EdgeS004G019082F02LogP5 * (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801) (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801 : Int) * 1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 = (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801 : Int) * 1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 := rfl
  have hBridge19 : (q11EdgeS004G019082F02LogP5 * (q11EdgeS004G019082F02LogY ^ 2)) = q11EdgeS004G019082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02LogY ^ 2) 5 q11EdgeS004G019082F02LogP5 q11EdgeS004G019082F02LogP6 q11EdgeS004G019082F02LogP5_exact hBridge19
def q11EdgeS004G019082F02LogPositive : QI := ⟨((105520115425 : Rat) / 34359738368), ((1688321848133 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082F02LogPositive_exact : logPos q11EdgeS004G019082F02LogArgument q11EdgeS004G019082F02LogK = q11EdgeS004G019082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082F02LogArgument q11EdgeS004G019082F02LogK q11EdgeS004G019082F02LogDown q11EdgeS004G019082F02LogUp q11EdgeS004G019082F02LogY q11EdgeS004G019082F02LogH0 q11EdgeS004G019082F02LogP6 q11EdgeS004G019082F02LogPositive
    q11EdgeS004G019082F02LogDown_exact q11EdgeS004G019082F02LogUp_exact q11EdgeS004G019082F02LogY_exact q11EdgeS004G019082F02LogH0_exact q11EdgeS004G019082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02LogDown = N3.frac (740943988133) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F02LogUp = N3.frac (370471994067) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082F02LogY = N3.frac (-358567639643) (1840455615909) := rfl
  have hBridge7 : q11EdgeS004G019082F02LogH0 = N3.frac (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708) (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265) := rfl
  have hBridge8 : q11EdgeS004G019082F02LogP6 = N3.frac (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801) (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (740943988133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740943988132 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1840455615909 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1840455615908 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-358567639643 : Int) * 1 < (0 : Int) * 1840455615909 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358567639642 rfl
  have hBridge16 : q11EdgeS004G019082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082F02LogY) = N3.frac (358567639643) (1840455615909) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-358567639643) (1840455615909))
  have hInt18 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-358567639643 : Int) * (19322311489346004355062824716667548082605052130410385468986510707600437210960805853907567540565303928966976298124642964709708 : Int) * (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) = (-6928355623181616723328075555631722956715903928988220538548278723830834511089042203220813581316103683710602826513279115268065744247754244 : Int) * 1840455615909 * 19075314433082974822421809814713461291061607695197157021423989723943788419724442363323419153065209385567898003754729062153265 := rfl
  have hBridge22 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0) = N3.frac (-6928355623181616723328075555631722956715903928988220538548278723830834511089042203220813581316103683710602826513279115268065744247754244) (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6928355623181616723328075555631722956715903928988220538548278723830834511089042203220813581316103683710602826513279115268065744247754244 : Int) * (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) = (-13856711246363233446656151111263445913431807857976441077096557447661669022178084406441627162632207367421205653026558230536131488495508488 : Int) * 1 * 35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) = N3.frac (-13856711246363233446656151111263445913431807857976441077096557447661669022178084406441627162632207367421205653026558230536131488495508488) (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2779902288479900960016767094100035292005482390665475807571317021526222430839843524846723141791250748990756062398978804344014171674518297951332683536936777871029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358567639643 : Int) * (4517031388246929836775867927830394564940463598927681833180034466037995155486914481361922380193481329213430253131948442254993222454232782801 : Int) * (2779902288479900960016767094100035292005482390665475807571317021526222430839843524846723141791250748990756062398978804344014171674518297951332683536936777871029 : Int) = (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 1840455615909 * 1510442449386049863269779406436707690749996760869307218767737987349588216143461757089054497300278665478603652975857330734357241229633003496037193681 := rfl
  have hBridge32 : ((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) = N3.frac (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043) (2779902288479900960016767094100035292005482390665475807571317021526222430839843524846723141791250748990756062398978804344014171674518297951332683536936777871029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1840455615909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-358567639643 : Int) * (-358567639643 : Int) * (3387276874130976533896281 : Int) = (128570752199152305167449 : Int) * 1840455615909 * 1840455615909 := rfl
  have hBridge37 : (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) = N3.frac (128570752199152305167449) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082F02LogY ^ 2) = (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogY) := pow_two q11EdgeS004G019082F02LogY
  have hBridge39 : (q11EdgeS004G019082F02LogY ^ 2) = N3.frac (128570752199152305167449) (3387276874130976533896281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3387276874130976533896281 - (128570752199152305167449 : Int) * 1) * (3387276874130976533896281 : Int) = (3258706121931824228728832 : Int) * 1 * 3387276874130976533896281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2)) = N3.frac (3258706121931824228728832) (3387276874130976533896281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2779902288479900960016767094100035292005482390665475807571317021526222430839843524846723141791250748990756062398978804344014171674518297951332683536936777871029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3387276874130976533896281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2674385632608153776012726730582567620309093298976881829569235616074806559245060901956883182087220562079702012577882145353332149944231537599802392224280229183488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3258706121931824228728832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 3387276874130976533896281 * (2674385632608153776012726730582567620309093298976881829569235616074806559245060901956883182087220562079702012577882145353332149944231537599802392224280229183488 : Int) = (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 2779902288479900960016767094100035292005482390665475807571317021526222430839843524846723141791250748990756062398978804344014171674518297951332683536936777871029 * (3258706121931824228728832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))) = N3.frac (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043) (2674385632608153776012726730582567620309093298976881829569235616074806559245060901956883182087220562079702012577882145353332149944231537599802392224280229183488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2674385632608153776012726730582567620309093298976881829569235616074806559245060901956883182087220562079702012577882145353332149944231537599802392224280229183488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * (1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 : Int) = (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 1 * 2674385632608153776012726730582567620309093298976881829569235616074806559245060901956883182087220562079702012577882145353332149944231537599802392224280229183488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2)))) = N3.frac (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043) (1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G019082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G019082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((370471994067 : Int) * 1099511627776 - (740943988133 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (740943988133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (740943988133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (740943988133 : Int) = (1 : Int) * 1099511627776 * (740943988133 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) / q11EdgeS004G019082F02LogDown) = N3.frac (1) (740943988133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13856711246363233446656151111263445913431807857976441077096557447661669022178084406441627162632207367421205653026558230536131488495508488 : Int) * 1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 - (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885) * (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) = (-203197274581214015897901343309093518403243919997171459645772822832610664312281773691254837698919696808739060438837032316236619524357114813727443562464457307783627 : Int) * 35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 * 1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) = N3.frac (-203197274581214015897901343309093518403243919997171459645772822832610664312281773691254837698919696808739060438837032316236619524357114813727443562464457307783627) (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-203197274581214015897901343309093518403243919997171459645772822832610664312281773691254837698919696808739060438837032316236619524357114813727443562464457307783627 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) * (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Int) = (30155758459180635972982341625640445771730316160959974636439496178764861310465178625154795344966951803978669543858864732945481352610015873315405599933493643700071394840716679073 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogK : Rat) * L2.lo)) = N3.frac (30155758459180635972982341625640445771730316160959974636439496178764861310465178625154795344966951803978669543858864732945481352610015873315405599933493643700071394840716679073) (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13856711246363233446656151111263445913431807857976441077096557447661669022178084406441627162632207367421205653026558230536131488495508488 : Int) * 1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 + (1619661283077045163214154220104850049184077913489659900777056239160631768858811705954940023882953053871049907640930761172943604106376676523426056180043 : Int) * 35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885) * (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) = (-203197273334074827928576567634194768922509382125431466258734699234277360158595311669969824113615878418865208958128603432719933421190539651817402639426394049150517 : Int) * 35107269573597563592502271885532924570794021507127817567050672915609052000518730373851974949518397084955413176238901470656709277330292885 * 1337192816304076888006363365291283810154546649488440914784617808037403279622530450978441591043610281039851006288941072676666074972115768799901196112140114591744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) = N3.frac (-203197273334074827928576567634194768922509382125431466258734699234277360158595311669969824113615878418865208958128603432719933421190539651817402639426394049150517) (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740943988133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-203197273334074827928576567634194768922509382125431466258734699234277360158595311669969824113615878418865208958128603432719933421190539651817402639426394049150517 : Int) * 740943988133 + (1 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) * (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) = (-203197273333380012608495099931791851670932254445910106165484696563643871597378797306386273701880723334792896690418125558087730108604334554907568082405932788022837 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 * 740943988133 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) / q11EdgeS004G019082F02LogDown)) = N3.frac (-203197273333380012608495099931791851670932254445910106165484696563643871597378797306386273701880723334792896690418125558087730108604334554907568082405932788022837) (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-203197273333380012608495099931791851670932254445910106165484696563643871597378797306386273701880723334792896690418125558087730108604334554907568082405932788022837 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440) * (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Int) = (30155758482981180774541414874478622780201307582267482624698537556199249308585741477353216161585152956629114791722211911388447863437251892902397056430301645689447459189240195167 : Int) * 514819234277069601882449895637144266909500460053049752192077856094400262654674223626700012551789958200342637421242312980516438864264570987961960503173944117821440 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) / q11EdgeS004G019082F02LogDown)) + ((q11EdgeS004G019082F02LogK : Rat) * L2.hi)) = N3.frac (30155758482981180774541414874478622780201307582267482624698537556199249308585741477353216161585152956629114791722211911388447863437251892902397056430301645689447459189240195167) (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3376643693600 : Int) * 9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 ≤ (30155758459180635972982341625640445771730316160959974636439496178764861310465178625154795344966951803978669543858864732945481352610015873315405599933493643700071394840716679073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5943048376799085629952014756572306888032291145055419308228458517217584634642910638498188162594753698703972598408780854347760442946645435435438553448907188731204049987224731648 rfl
  have hInt115 : (30155758459180635972982341625640445771730316160959974636439496178764861310465178625154795344966951803978669543858864732945481352610015873315405599933493643700071394840716679073 : Int) * 1099511627776 < ((3376643693600 : Int)+1) * 9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3876349249640382789741930091243097372784291726439822852417557719934519984472427183971523380522577962526927926135788408738872073232717261936272424165952280068795950012775268351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogK : Rat) * L2.lo))) = N3.frac (3376643693600) 1099511627776 := root129_rdn_cert (3376643693600 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3376643696266 : Int)-1) * 9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 < (30155758482981180774541414874478622780201307582267482624698537556199249308585741477353216161585152956629114791722211911388447863437251892902397056430301645689447459189240195167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6224130633447277597669698724877870330188857031056742438816328958756865010270585973238466614596387727746716864774540226381509035977052507236140025329545607188816212716098158591 rfl
  have hInt119 : (30155758482981180774541414874478622780201307582267482624698537556199249308585741477353216161585152956629114791722211911388447863437251892902397056430301645689447459189240195167 : Int) * 1099511627776 ≤ (3376643696266 : Int) * 9819397626439468419693944847815404260816582871495242160646016237152104619115337822469711543117331661230900524544569263086632516179362697371710977614859468800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3595266992992190822024246122937533930627725840438499721829687278395239608844751849231244928520943933484183659770029036705123480202310190135570952285313861611183787283901841408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) / q11EdgeS004G019082F02LogDown)) + ((q11EdgeS004G019082F02LogK : Rat) * L2.hi))) = N3.frac (3376643696266) 1099511627776 := root129_rup_cert (3376643696266 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082F02LogPositive.lo = N3.frac (105520115425) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G019082F02LogPositive.hi = N3.frac (1688321848133) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3376643693600 : Int) * 34359738368 = (105520115425 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogK : Rat) * L2.lo))) = q11EdgeS004G019082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3376643696266 : Int) * 549755813888 = (1688321848133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082F02LogY * q11EdgeS004G019082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F02LogY) * q11EdgeS004G019082F02LogP6) / ((1 : Rat) - (q11EdgeS004G019082F02LogY ^ 2))))) + ((q11EdgeS004G019082F02LogUp - q11EdgeS004G019082F02LogDown) / q11EdgeS004G019082F02LogDown)) + ((q11EdgeS004G019082F02LogK : Rat) * L2.hi))) = q11EdgeS004G019082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082F02LogValue : QI := ⟨((105520115425 : Rat) / 34359738368), ((1688321848133 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082F02LogValue_exact : logI q11EdgeS004G019082F02LogArgument = q11EdgeS004G019082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082F02LogArgument q11EdgeS004G019082F02LogK q11EdgeS004G019082F02LogPositive q11EdgeS004G019082F02LogValue q11EdgeS004G019082F02LogK_exact q11EdgeS004G019082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02LogArgument = N3.frac (1133015594882370103199240136982021518581801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (1133015594882370103199240136982021518581801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133015594882370103199240136982021518581800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F02LogPositive.lo = N3.frac (105520115425) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G019082F02LogPositive.hi = N3.frac (1688321848133) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G019082F02LogValue.lo = N3.frac (105520115425) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G019082F02LogValue.hi = N3.frac (1688321848133) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (105520115425 : Int) * 34359738368 = (105520115425 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G019082F02LogPositive.lo = q11EdgeS004G019082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688321848133 : Int) * 549755813888 = (1688321848133 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G019082F02LogPositive.hi = q11EdgeS004G019082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082F02AtanMagnitude : Rat := ((1049938266788035270349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082F02AtanReduced : Rat := ((175057792790000000000 : Rat) / 1049938266788035270349)
def q11EdgeS004G019082F02AtanRatio : Rat := ((-349707095628035270349 : Rat) / 4374810859942141081396)
def q11EdgeS004G019082F02AtanDown : Rat := ((-87891118101 : Rat) / 1099511627776)
def q11EdgeS004G019082F02AtanUp : Rat := ((-21972779525 : Rat) / 274877906944)
def q11EdgeS004G019082F02AtanIndex : Nat := 1
theorem q11EdgeS004G019082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082F02AtanArgument = q11EdgeS004G019082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082F02AtanArgument = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (1049938266788035270349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049938266788035270349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082F02AtanMagnitude = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1049938266788035270349 : Int) * 175057792790000000000 = (1049938266788035270349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082F02AtanArgument = q11EdgeS004G019082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082F02AtanMagnitude = q11EdgeS004G019082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G019082F02AtanMagnitude = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (1049938266788035270349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874880473998035270348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (1049938266788035270349 : Int) = (175057792790000000000 : Int) * 1 * (1049938266788035270349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082F02AtanMagnitude) = N3.frac (175057792790000000000) (1049938266788035270349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082F02AtanReduced = N3.frac (175057792790000000000) (1049938266788035270349) := rfl
  have hInt14 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 1049938266788035270349 = (175057792790000000000 : Int) * 1049938266788035270349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082F02AtanMagnitude) = q11EdgeS004G019082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082F02AtanIndex_exact : atIdx q11EdgeS004G019082F02AtanReduced = q11EdgeS004G019082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G019082F02AtanReduced = N3.frac (175057792790000000000) (1049938266788035270349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1049938266788035270349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049938266788035270348 rfl
  have hInt12 : (1 : Int) * 1049938266788035270349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350524075531964729651 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1049938266788035270349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049938266788035270348 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (175057792790000000000 : Int) * 8 < (3 : Int) * 1049938266788035270349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749352458044105811046 rfl
  have hBridge25 : q11EdgeS004G019082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G019082F02AtanIndex]
theorem q11EdgeS004G019082F02AtanRatio_exact : (q11EdgeS004G019082F02AtanReduced - (q11EdgeS004G019082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082F02AtanReduced * ((q11EdgeS004G019082F02AtanIndex : Rat) / 4)) = q11EdgeS004G019082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G019082F02AtanReduced = N3.frac (175057792790000000000) (1049938266788035270349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G019082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G019082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4199753067152141081396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (1 : Int) * 1049938266788035270349) * (4199753067152141081396 : Int) = (-349707095628035270349 : Int) * 1049938266788035270349 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082F02AtanReduced - ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-349707095628035270349) (4199753067152141081396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (1049938266788035270349 : Int) = (43764448197500000000 : Int) * 1049938266788035270349 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082F02AtanReduced * ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (1049938266788035270349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1049938266788035270349 + (43764448197500000000 : Int) * 1) * (1049938266788035270349 : Int) = (1093702714985535270349 : Int) * 1 * 1049938266788035270349 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082F02AtanReduced * ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1093702714985535270349) (1049938266788035270349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4199753067152141081396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1049938266788035270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4374810859942141081396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1093702714985535270349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-349707095628035270349 : Int) * 1049938266788035270349 * (4374810859942141081396 : Int) = (-349707095628035270349 : Int) * 4199753067152141081396 * (1093702714985535270349 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F02AtanReduced - ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F02AtanReduced * ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-349707095628035270349) (4374810859942141081396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082F02AtanRatio = N3.frac (-349707095628035270349) (4374810859942141081396) := rfl
  have hInt35 : (4374810859942141081396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4374810859942141081396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-349707095628035270349 : Int) * 4374810859942141081396 = (-349707095628035270349 : Int) * 4374810859942141081396 := rfl
  have hBridge38 : ((q11EdgeS004G019082F02AtanReduced - ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F02AtanReduced * ((q11EdgeS004G019082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082F02AtanDown_exact : rdn q11EdgeS004G019082F02AtanRatio = q11EdgeS004G019082F02AtanDown := by
  have hBridge1 : q11EdgeS004G019082F02AtanRatio = N3.frac (-349707095628035270349) (4374810859942141081396) := rfl
  have hInt2 : 0 < (4374810859942141081396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87891118101 : Int) * 4374810859942141081396 ≤ (-349707095628035270349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1913738689610472335172 rfl
  have hInt4 : (-349707095628035270349 : Int) * 1099511627776 < ((-87891118101 : Int)+1) * 4374810859942141081396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461072170331668746223 rfl
  have hBridge5 : (rdn q11EdgeS004G019082F02AtanRatio) = N3.frac (-87891118101) 1099511627776 := root129_rdn_cert (-87891118101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87891118101 : Int) * 1099511627776 = (-87891118101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082F02AtanRatio) = q11EdgeS004G019082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082F02AtanUp_exact : rup q11EdgeS004G019082F02AtanRatio = q11EdgeS004G019082F02AtanUp := by
  have hBridge1 : q11EdgeS004G019082F02AtanRatio = N3.frac (-349707095628035270349) (4374810859942141081396) := rfl
  have hInt2 : 0 < (4374810859942141081396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87891118100 : Int)-1) * 4374810859942141081396 < (-349707095628035270349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1913738689610472335171 rfl
  have hInt4 : (-349707095628035270349 : Int) * 1099511627776 ≤ (-87891118100 : Int) * 4374810859942141081396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2461072170331668746224 rfl
  have hBridge5 : (rup q11EdgeS004G019082F02AtanRatio) = N3.frac (-87891118100) 1099511627776 := root129_rup_cert (-87891118100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F02AtanUp = N3.frac (-21972779525) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87891118100 : Int) * 274877906944 = (-21972779525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082F02AtanRatio) = q11EdgeS004G019082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082F02AtanH0 : Rat := ((992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G019082F02AtanH1 : Rat := ((819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G019082F02AtanH2 : Rat := ((135429350526114950092943706294859278527458274033258425609891301519769936677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G019082F02AtanH3 : Rat := ((15997037366861452477078039728506303750689806624215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G019082F02AtanH4 : Rat := ((13228660377991525553152127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F02AtanP1 : Rat := ((7724848641043929846201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082F02AtanP2 : Rat := ((59673286527038249706452197557069243514132401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082F02AtanP3 : Rat := ((460967106335016471299346902967838544139084261946800294145880858601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082F02AtanP4 : Rat := ((3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082F02AtanP5 : Rat := ((27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082F02AtanP6 : Rat := ((212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082F02AtanH6_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 6 0 = q11EdgeS004G019082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082F02AtanH5_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 5 1 = q11EdgeS004G019082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7724848641043929846201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH6)) = q11EdgeS004G019082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 5 0 q11EdgeS004G019082F02AtanH6 q11EdgeS004G019082F02AtanH5 q11EdgeS004G019082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a774d61bc2df8e3d : q11EdgeS004G019082F02AtanH4 = N3.frac (13228660377991525553152127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanH4_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 4 2 = q11EdgeS004G019082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH4 = N3.frac (13228660377991525553152127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a774d61bc2df8e3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7724848641043929846201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7724848641043929846201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH5) = N3.frac (-7724848641043929846201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7724848641043929846201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13228660377991525553152127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH5)) = N3.frac (13228660377991525553152127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13228660377991525553152127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13228660377991525553152127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH5)) = q11EdgeS004G019082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 4 1 q11EdgeS004G019082F02AtanH5 q11EdgeS004G019082F02AtanH4 q11EdgeS004G019082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3320b74195bbc17 : q11EdgeS004G019082F02AtanH3 = N3.frac (15997037366861452477078039728506303750689806624215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanH3_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 3 3 = q11EdgeS004G019082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH3 = N3.frac (15997037366861452477078039728506303750689806624215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3320b74195bbc17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH4 = N3.frac (13228660377991525553152127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a774d61bc2df8e3d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7724848641043929846201 : Int) * (13228660377991525553152127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11354377682639946166070490196115637932207335503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH4) = N3.frac (-11354377682639946166070490196115637932207335503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11354377682639946166070490196115637932207335503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15997037366861452477078039728506303750689806624215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH4)) = N3.frac (15997037366861452477078039728506303750689806624215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15997037366861452477078039728506303750689806624215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15997037366861452477078039728506303750689806624215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH4)) = q11EdgeS004G019082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 3 2 q11EdgeS004G019082F02AtanH4 q11EdgeS004G019082F02AtanH3 q11EdgeS004G019082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0287c9307d96f986 : q11EdgeS004G019082F02AtanH2 = N3.frac (135429350526114950092943706294859278527458274033258425609891301519769936677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanH2_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 2 4 = q11EdgeS004G019082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH2 = N3.frac (135429350526114950092943706294859278527458274033258425609891301519769936677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0287c9307d96f986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH3 = N3.frac (15997037366861452477078039728506303750689806624215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b3320b74195bbc17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7724848641043929846201 : Int) * (15997037366861452477078039728506303750689806624215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-123574692364128656994040252469089438251597205232846833094475195952357215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH3) = N3.frac (-123574692364128656994040252469089438251597205232846833094475195952357215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-123574692364128656994040252469089438251597205232846833094475195952357215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135429350526114950092943706294859278527458274033258425609891301519769936677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH3)) = N3.frac (135429350526114950092943706294859278527458274033258425609891301519769936677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135429350526114950092943706294859278527458274033258425609891301519769936677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135429350526114950092943706294859278527458274033258425609891301519769936677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH3)) = q11EdgeS004G019082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 2 3 q11EdgeS004G019082F02AtanH3 q11EdgeS004G019082F02AtanH2 q11EdgeS004G019082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f735904572db6ce8 : q11EdgeS004G019082F02AtanH1 = N3.frac (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanH1_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 1 5 = q11EdgeS004G019082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH1 = N3.frac (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f735904572db6ce8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH2 = N3.frac (135429350526114950092943706294859278527458274033258425609891301519769936677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0287c9307d96f986
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7724848641043929846201 : Int) * (135429350526114950092943706294859278527458274033258425609891301519769936677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1046171234369121097774972561452976650691960613012671001608094371298645954472070716836124119014077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH2) = N3.frac (-1046171234369121097774972561452976650691960613012671001608094371298645954472070716836124119014077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1046171234369121097774972561452976650691960613012671001608094371298645954472070716836124119014077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH2)) = N3.frac (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH2)) = q11EdgeS004G019082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 1 4 q11EdgeS004G019082F02AtanH2 q11EdgeS004G019082F02AtanH1 q11EdgeS004G019082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c6968a9e6aab879 : q11EdgeS004G019082F02AtanH0 = N3.frac (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanH0_exact : hsum (-q11EdgeS004G019082F02AtanDown ^ 2) 0 6 = q11EdgeS004G019082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge8 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (-7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F02AtanH0 = N3.frac (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c6968a9e6aab879
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F02AtanH1 = N3.frac (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f735904572db6ce8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7724848641043929846201 : Int) * (819216495126443018428758439190918634169965359268273303424786735897658656562130399608332031113539529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2109441143032758176236519830716338172539490311678529781301232472877379825368355899979327096893298748020129942425901326443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH1) = N3.frac (-2109441143032758176236519830716338172539490311678529781301232472877379825368355899979327096893298748020129942425901326443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2109441143032758176236519830716338172539490311678529781301232472877379825368355899979327096893298748020129942425901326443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH1)) = N3.frac (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F02AtanDown ^ 2)) * q11EdgeS004G019082F02AtanH1)) = q11EdgeS004G019082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F02AtanDown ^ 2) 0 5 q11EdgeS004G019082F02AtanH1 q11EdgeS004G019082F02AtanH0 q11EdgeS004G019082F02AtanH1_exact hBridge33
theorem q11EdgeS004G019082F02AtanP0_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8a01665b4174280 : q11EdgeS004G019082F02AtanP1 = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP1_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP1 = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8a01665b4174280
  have hBridge2 : q11EdgeS004G019082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP0 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7724848641043929846201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7724848641043929846201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP0 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 0 q11EdgeS004G019082F02AtanP0 q11EdgeS004G019082F02AtanP1 q11EdgeS004G019082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8163b16449fae275 : q11EdgeS004G019082F02AtanP2 = N3.frac (59673286527038249706452197557069243514132401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP2_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP2 = N3.frac (59673286527038249706452197557069243514132401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8163b16449fae275
  have hBridge2 : q11EdgeS004G019082F02AtanP1 = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8a01665b4174280
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7724848641043929846201 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (59673286527038249706452197557069243514132401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP1 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (59673286527038249706452197557069243514132401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59673286527038249706452197557069243514132401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (59673286527038249706452197557069243514132401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP1 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 1 q11EdgeS004G019082F02AtanP1 q11EdgeS004G019082F02AtanP2 q11EdgeS004G019082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_392b30770f8d7caf : q11EdgeS004G019082F02AtanP3 = N3.frac (460967106335016471299346902967838544139084261946800294145880858601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP3_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP3 = N3.frac (460967106335016471299346902967838544139084261946800294145880858601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_392b30770f8d7caf
  have hBridge2 : q11EdgeS004G019082F02AtanP2 = N3.frac (59673286527038249706452197557069243514132401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8163b16449fae275
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59673286527038249706452197557069243514132401 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (460967106335016471299346902967838544139084261946800294145880858601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP2 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (460967106335016471299346902967838544139084261946800294145880858601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460967106335016471299346902967838544139084261946800294145880858601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (460967106335016471299346902967838544139084261946800294145880858601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP2 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 2 q11EdgeS004G019082F02AtanP2 q11EdgeS004G019082F02AtanP3 q11EdgeS004G019082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13357eab8d111c9c : q11EdgeS004G019082F02AtanP4 = N3.frac (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP4_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP4 = N3.frac (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13357eab8d111c9c
  have hBridge2 : q11EdgeS004G019082F02AtanP3 = N3.frac (460967106335016471299346902967838544139084261946800294145880858601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_392b30770f8d7caf
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460967106335016471299346902967838544139084261946800294145880858601 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP3 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP3 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 3 q11EdgeS004G019082F02AtanP3 q11EdgeS004G019082F02AtanP4 q11EdgeS004G019082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_210f93dbd88f0a76 : q11EdgeS004G019082F02AtanP5 = N3.frac (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP5_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP5 = N3.frac (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_210f93dbd88f0a76
  have hBridge2 : q11EdgeS004G019082F02AtanP4 = N3.frac (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13357eab8d111c9c
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3560901124938004693114392713943648484479346393577657988111510540077738118017011758024801 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP4 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP4 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 4 q11EdgeS004G019082F02AtanP4 q11EdgeS004G019082F02AtanP5 q11EdgeS004G019082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa341c233f44b850 : q11EdgeS004G019082F02AtanP6 = N3.frac (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanP6_exact : (q11EdgeS004G019082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G019082F02AtanP6 = N3.frac (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa341c233f44b850
  have hBridge2 : q11EdgeS004G019082F02AtanP5 = N3.frac (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_210f93dbd88f0a76
  have hBridge3 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87891118101 : Int) * (-87891118101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7724848641043929846201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F02AtanDown ^ 2) = (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanDown) := pow_two q11EdgeS004G019082F02AtanDown
  have hBridge10 : (q11EdgeS004G019082F02AtanDown ^ 2) = N3.frac (7724848641043929846201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27507422215869146601611833045676226221535048047100606860056866881544209079781016375967347362777079135473631001 : Int) * (7724848641043929846201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F02AtanP5 * (q11EdgeS004G019082F02AtanDown ^ 2)) = N3.frac (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F02AtanP5 * (q11EdgeS004G019082F02AtanDown ^ 2)) = q11EdgeS004G019082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F02AtanDown ^ 2) 5 q11EdgeS004G019082F02AtanP5 q11EdgeS004G019082F02AtanP6 q11EdgeS004G019082F02AtanP5_exact hBridge19
def q11EdgeS004G019082F02AtanSeries : QI := ⟨((-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781 : Rat) / (5005 * 2 ^ 520)), ((-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082F02AtanShifted : QI := ⟨((270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211 : Rat) / (477313995361328125 * 2 ^ 520)), ((270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G019082F02AtanPositive : QI := ⟨((2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G019082F02AtanValue : QI := ⟨((1545456566533 : Rat) / 1099511627776), ((1545456566535 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c576d03888a614a3 : q11EdgeS004G019082F02AtanSeries.lo = N3.frac (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_218f82ee578c8552 : q11EdgeS004G019082F02AtanSeries.hi = N3.frac (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanSeries_exact : atser q11EdgeS004G019082F02AtanRatio = q11EdgeS004G019082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082F02AtanRatio q11EdgeS004G019082F02AtanDown q11EdgeS004G019082F02AtanUp q11EdgeS004G019082F02AtanH0 q11EdgeS004G019082F02AtanP6 q11EdgeS004G019082F02AtanSeries
    q11EdgeS004G019082F02AtanDown_exact q11EdgeS004G019082F02AtanUp_exact q11EdgeS004G019082F02AtanH0_exact q11EdgeS004G019082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02AtanDown = N3.frac (-87891118101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F02AtanUp = N3.frac (-21972779525) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G019082F02AtanH0 = N3.frac (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c6968a9e6aab879
  have hBridge7 : q11EdgeS004G019082F02AtanP6 = N3.frac (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa341c233f44b850
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-87891118101 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87891118100 rfl
  have hBridge11 : q11EdgeS004G019082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-87891118101 : Int) * (992056761920427048841292361390443233444397239927572522658502619795271954651115504032434133915959766354802591267081883623317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-87192978024843893314064922140436618803397830831232709275220952248244147807654309016306810198511269433454320817595925067174492244361017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) = N3.frac (-87192978024843893314064922140436618803397830831232709275220952248244147807654309016306810198511269433454320817595925067174492244361017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082F02AtanDown) = N3.frac (87891118101) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-87891118101) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (87891118101 : Int) * (212490673122878382586620039144160816697831826866468944908025840375950755183586412519747076123879161707857673368079682294164955677201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) = N3.frac (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat)) = N3.frac (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-87192978024843893314064922140436618803397830831232709275220952248244147807654309016306810198511269433454320817595925067174492244361017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) - (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat))) = N3.frac (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-87192978024843893314064922140436618803397830831232709275220952248244147807654309016306810198511269433454320817595925067174492244361017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18676042846803890408980483722832681304925749925757406793760161719242462064000731319511995262253300707918195629692973800095010742600303524115301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1370327951503214614264199310324694073244669262618919712912945883886015391730582382604247689042977700517421695078891022558095103003959385939391517414773181642011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) + (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat))) = N3.frac (-1370327951503214614264199310324694073244669262618919712912945883886015391730582382604247689042977700517421695078891022558095103003959385939391517414773181642011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21972779525 : Int) * 1099511627776 - (-87891118101 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G019082F02AtanUp - q11EdgeS004G019082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1370327951503214614264199310324694073244669262618919712912945883886015391730582382604247689042977700517421695078891022558095103003959385939391517414773181642011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) + (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F02AtanUp - q11EdgeS004G019082F02AtanDown)) = N3.frac (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082F02AtanSeries.lo = N3.frac (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c576d03888a614a3
  have hBridge53 : q11EdgeS004G019082F02AtanSeries.hi = N3.frac (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_218f82ee578c8552
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) - (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat))) = q11EdgeS004G019082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082F02AtanDown * q11EdgeS004G019082F02AtanH0) + (((-q11EdgeS004G019082F02AtanDown) * q11EdgeS004G019082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F02AtanUp - q11EdgeS004G019082F02AtanDown)) = q11EdgeS004G019082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9bb72d316df5a725 : q11EdgeS004G019082F02AtanShifted.lo = N3.frac (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd58e139aa0af8bf : q11EdgeS004G019082F02AtanShifted.hi = N3.frac (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanShifted_exact : atanS q11EdgeS004G019082F02AtanReduced = q11EdgeS004G019082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082F02AtanReduced q11EdgeS004G019082F02AtanRatio q11EdgeS004G019082F02AtanIndex q11EdgeS004G019082F02AtanSeries q11EdgeS004G019082F02AtanShifted
    q11EdgeS004G019082F02AtanIndex_exact q11EdgeS004G019082F02AtanRatio_exact q11EdgeS004G019082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082F02AtanSeries.lo = N3.frac (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c576d03888a614a3
  have hBridge9 : q11EdgeS004G019082F02AtanSeries.hi = N3.frac (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_218f82ee578c8552
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1370327951503228994817191349320308988217135843783524505740388717089246587055106199300036969606093724753773630120436119568729966593785459097663319648486750423781 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G019082F02AtanSeries.lo) = N3.frac (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1370327951487590262769867769206629179109554465258647979208907703275965311147657397051454762114275568471588917763236088767832462856367668821116679546815199311131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G019082F02AtanSeries.hi) = N3.frac (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082F02AtanShifted.lo = N3.frac (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bb72d316df5a725
  have hBridge21 : q11EdgeS004G019082F02AtanShifted.hi = N3.frac (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd58e139aa0af8bf
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G019082F02AtanSeries.lo) = q11EdgeS004G019082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G019082F02AtanSeries.hi) = q11EdgeS004G019082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a1ba746c67e37253 : q11EdgeS004G019082F02AtanPositive.lo = N3.frac (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_303eccd7e92a925b : q11EdgeS004G019082F02AtanPositive.hi = N3.frac (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F02AtanPositive_exact : atanP q11EdgeS004G019082F02AtanMagnitude = q11EdgeS004G019082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082F02AtanMagnitude q11EdgeS004G019082F02AtanReduced q11EdgeS004G019082F02AtanShifted q11EdgeS004G019082F02AtanPositive
    q11EdgeS004G019082F02AtanReduced_exact q11EdgeS004G019082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02AtanMagnitude = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (1049938266788035270349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 874880473998035270348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082F02AtanShifted.lo = N3.frac (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bb72d316df5a725
  have hBridge24 : q11EdgeS004G019082F02AtanShifted.hi = N3.frac (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd58e139aa0af8bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (270671725695991763804753624053917266105052667049961922958533263166955883656704037365109777587758931036009137981337963087905497832000035054952444893769247583601613985787642837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F02AtanShifted.hi) = N3.frac (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (270671725694500338092007777076432228231682897760537131662154694756988602364602359292961850196256224048336511165665030382163723103612950859717913905876130354623272595979271211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F02AtanShifted.lo) = N3.frac (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082F02AtanPositive.lo = N3.frac (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ba746c67e37253
  have hBridge46 : q11EdgeS004G019082F02AtanPositive.hi = N3.frac (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_303eccd7e92a925b
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F02AtanShifted.hi) = q11EdgeS004G019082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F02AtanShifted.lo) = q11EdgeS004G019082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082F02AtanValue_exact : atanI q11EdgeS004G019082F02AtanArgument = q11EdgeS004G019082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082F02AtanArgument q11EdgeS004G019082F02AtanMagnitude q11EdgeS004G019082F02AtanPositive q11EdgeS004G019082F02AtanValue
    q11EdgeS004G019082F02AtanMagnitude_exact q11EdgeS004G019082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02AtanArgument = N3.frac (1049938266788035270349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (1049938266788035270349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049938266788035270349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F02AtanPositive.lo = N3.frac (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ba746c67e37253
  have hBridge10 : q11EdgeS004G019082F02AtanPositive.hi = N3.frac (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_303eccd7e92a925b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1545456566533 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1241686168493310525334082752907021011681024839156948686524574104205581727500505580572814671707336932569816411702756375500606454206458728110640977914134302230328577462766665728 rfl
  have hInt13 : (2302814160799619006192242890153349229109328756720252139028998106463334911252707257369179772156672996906954953796201269624342192774636864434725751992743523987896710428895247403 : Int) * 1099511627776 < ((1545456566533 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 396645830758708480607518690355192364003404504887605240611813225526533237600034034146262009501778098084202373703087440039506782694756911112549950144348385769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G019082F02AtanPositive.lo) = N3.frac (1545456566533) 1099511627776 := root129_rdn_cert (1545456566533 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1545456566535 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1243194091376284136866344082865310122148958317579805396592321430321168007977358017253855697603240831394120870424900976180785267858588186112824310973813320579257458715938258943 rfl
  have hInt17 : (2302814160801110431913180397127094362012406533225987997203798821593524962180490872089988274373678401968222964017919777483354061430053167707660849165142719412991006458996032469 : Int) * 1099511627776 ≤ (1545456566535 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 395137907875734869075257360396903253535471026464748530544065899410946957123181597465220983605874199259897914980942839359327969042627453110366617084669367420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G019082F02AtanPositive.hi) = N3.frac (1545456566535) 1099511627776 := root129_rup_cert (1545456566535 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082F02AtanValue.lo = N3.frac (1545456566533) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082F02AtanValue.hi = N3.frac (1545456566535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545456566533 : Int) * 1099511627776 = (1545456566533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082F02AtanPositive.lo) = q11EdgeS004G019082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545456566535 : Int) * 1099511627776 = (1545456566535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082F02AtanPositive.hi) = q11EdgeS004G019082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082F02 : EV := ⟨⟨((1938668884969 : Rat) / 549755813888), ((1938668888023 : Rat) / 549755813888)⟩, ⟨((105520115425 : Rat) / 68719476736), ((1688321848133 : Rat) / 1099511627776)⟩, ⟨((1545456566533 : Rat) / 1099511627776), ((1545456566535 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082F02AtU_exact : edge q11EdgeS004G019082F02U q11EdgeS004G019082Y = q11EdgeS004G019082F02 := by
  refine q11Edge082_exact q11EdgeS004G019082F02U q11EdgeS004G019082Y q11EdgeS004G019082F02LogArgument q11EdgeS004G019082F02AtanArgument q11EdgeS004G019082F02LogValue q11EdgeS004G019082F02AtanValue q11EdgeS004G019082F02
    q11EdgeS004G019082F02LogArgument_exact q11EdgeS004G019082F02AtanArgument_exact q11EdgeS004G019082F02LogValue_exact q11EdgeS004G019082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F02U = N3.frac (1049938266788035270349) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (1049938266788035270349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049938266788035270349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082F02LogValue.lo = N3.frac (105520115425) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G019082F02LogValue.hi = N3.frac (1688321848133) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (105520115425 : Int) * (68719476736 : Int) = (105520115425 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) = N3.frac (105520115425) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688321848133 : Int) * (1099511627776 : Int) = (1688321848133 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) = N3.frac (1688321848133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082F02AtanValue.lo = N3.frac (1545456566533) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082F02AtanValue.hi = N3.frac (1545456566535) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((105520115425 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (36800638689 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) - (1 : Rat)) = N3.frac (36800638689) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1049938266788035270349 : Int) * (36800638689 : Int) * (15751793962943668058513735680000 : Int) = (38638398801821374532301983932461 : Int) * 229218770443457005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) - (1 : Rat))) = N3.frac (38638398801821374532301983932461) (15751793962943668058513735680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1545456566533 : Int) * (393794849073591701462843392 : Int) = (422725336546998066714171875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.lo) = N3.frac (422725336546998066714171875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15751793962943668058513735680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((38638398801821374532301983932461 : Int) * 393794849073591701462843392 + (422725336546998066714171875 : Int) * 15751793962943668058513735680000) * (15751793962943668058513735680000 : Int) = (55547412263701297200868858932461 : Int) * 15751793962943668058513735680000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.lo)) = N3.frac (55547412263701297200868858932461) (15751793962943668058513735680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688321848133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (588810220357 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) - (1 : Rat)) = N3.frac (588810220357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1049938266788035270349 : Int) * (588810220357 : Int) * (252028703407098688936219770880000 : Int) = (618214382228709702145282758294593 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) - (1 : Rat))) = N3.frac (618214382228709702145282758294593) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1545456566535 : Int) * (393794849073591701462843392 : Int) = (422725336547545122316640625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.hi) = N3.frac (422725336547545122316640625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((618214382228709702145282758294593 : Int) * 393794849073591701462843392 + (422725336547545122316640625 : Int) * 252028703407098688936219770880000) * (252028703407098688936219770880000 : Int) = (888758597619138580427932758294593 : Int) * 252028703407098688936219770880000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.hi)) = N3.frac (888758597619138580427932758294593) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15751793962943668058513735680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3877337769938 : Int) * 15751793962943668058513735680000 ≤ (55547412263701297200868858932461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3904924054701530105129767796736 rfl
  have hInt80 : (55547412263701297200868858932461 : Int) * 1099511627776 < ((3877337769938 : Int)+1) * 15751793962943668058513735680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11846869908242137953383967883263 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.lo))) = N3.frac (3877337769938) 1099511627776 := root129_rdn_cert (3877337769938 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (252028703407098688936219770880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3877337776046 : Int)-1) * 252028703407098688936219770880000 < (888758597619138580427932758294593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149113831440628457942862599815167 rfl
  have hInt84 : (888758597619138580427932758294593 : Int) * 1099511627776 ≤ (3877337776046 : Int) * 252028703407098688936219770880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102914871966470230993357171064832 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.hi))) = N3.frac (3877337776046) 1099511627776 := root129_rup_cert (3877337776046 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082F02.g.lo = N3.frac (1938668884969) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3877337769938 : Int) * 549755813888 = (1938668884969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.lo))) = q11EdgeS004G019082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082F02.g.hi = N3.frac (1938668888023) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3877337776046 : Int) * 549755813888 = (1938668888023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F02AtanValue.hi))) = q11EdgeS004G019082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082F02.l.lo = N3.frac (105520115425) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105520115425 : Int) * 68719476736 = (105520115425 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.lo) = q11EdgeS004G019082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082F02.l.hi = N3.frac (1688321848133) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688321848133 : Int) * 1099511627776 = (1688321848133 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F02LogValue.hi) = q11EdgeS004G019082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082F02.a.lo = N3.frac (1545456566533) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1545456566533 : Int) * 1099511627776 = (1545456566533 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082F02AtanValue.lo = q11EdgeS004G019082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082F02.a.hi = N3.frac (1545456566535) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1545456566535 : Int) * 1099511627776 = (1545456566535 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082F02AtanValue.hi = q11EdgeS004G019082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082F02_exact : edge (q11EdgeS004G019082X + frequencyEdge 2) q11EdgeS004G019082Y = q11EdgeS004G019082F02 := by
  rw [q11EdgeS004G019082F02U_exact]
  exact q11EdgeS004G019082F02AtU_exact

end Li2Lean.P0.Q11Data
end
