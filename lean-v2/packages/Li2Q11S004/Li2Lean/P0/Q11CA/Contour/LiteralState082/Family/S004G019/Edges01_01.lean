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
def q11EdgeS004G019082P01U : Rat := ((195467150881548190487 : Rat) / 114609385221728502500)
def q11EdgeS004G019082P01LogArgument : Rat := ((45868714777876569537454216250904037297169 : Rat) / 13135311180902559666155453820892506250000)
def q11EdgeS004G019082P01AtanArgument : Rat := ((195467150881548190487 : Rat) / 87528896395000000000)
theorem q11EdgeS004G019082P01U_exact : q11EdgeS004G019082X - pinnedEdge 1 = q11EdgeS004G019082P01U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (12 : Int) * 229218770443457005000) * (114609385221728502500 : Int) = (195467150881548190487 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 1) = N3.frac (195467150881548190487) (114609385221728502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P01U = N3.frac (195467150881548190487) (114609385221728502500) := rfl
  have hInt9 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (195467150881548190487 : Int) * 114609385221728502500 = (195467150881548190487 : Int) * 114609385221728502500 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 1) = q11EdgeS004G019082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P01LogArgument_exact : q11EdgeS004G019082P01U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P01LogArgument := by
  have hBridge1 : q11EdgeS004G019082P01U = N3.frac (195467150881548190487) (114609385221728502500) := rfl
  have hInt2 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (195467150881548190487 : Int) * (195467150881548190487 : Int) * (13135311180902559666155453820892506250000 : Int) = (38207407073749925541429216250904037297169 : Int) * 114609385221728502500 * 114609385221728502500 := rfl
  have hBridge6 : (q11EdgeS004G019082P01U * q11EdgeS004G019082P01U) = N3.frac (38207407073749925541429216250904037297169) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01U ^ 2) = (q11EdgeS004G019082P01U * q11EdgeS004G019082P01U) := pow_two q11EdgeS004G019082P01U
  have hBridge8 : (q11EdgeS004G019082P01U ^ 2) = N3.frac (38207407073749925541429216250904037297169) (13135311180902559666155453820892506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38207407073749925541429216250904037297169 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 13135311180902559666155453820892506250000) * (13135311180902559666155453820892506250000 : Int) = (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P01U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P01LogArgument = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := rfl
  have hInt23 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 = (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P01U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P01AtanArgument_exact : q11EdgeS004G019082P01U / q11EdgeS004G019082Y = q11EdgeS004G019082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P01U = N3.frac (195467150881548190487) (114609385221728502500) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (195467150881548190487 : Int) * 45843754088691401 * (87528896395000000000 : Int) = (195467150881548190487 : Int) * 114609385221728502500 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P01U / q11EdgeS004G019082Y) = N3.frac (195467150881548190487) (87528896395000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P01AtanArgument = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hInt10 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195467150881548190487 : Int) * 87528896395000000000 = (195467150881548190487 : Int) * 87528896395000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P01U / q11EdgeS004G019082Y) = q11EdgeS004G019082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P01LogK : Int := 2
def q11EdgeS004G019082P01LogDown : Rat := ((239969501649 : Rat) / 274877906944)
def q11EdgeS004G019082P01LogUp : Rat := ((959878006597 : Rat) / 1099511627776)
def q11EdgeS004G019082P01LogY : Rat := ((-34908405295 : Rat) / 514847408593)
theorem q11EdgeS004G019082P01LogK_exact : logRed q11EdgeS004G019082P01LogArgument = q11EdgeS004G019082P01LogK := by
  have hBridge1 : q11EdgeS004G019082P01LogArgument = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := rfl
  have hInt2 : (13135311180902559666155453820892506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6559980639278970191528264576882232720929 : Int) * 45868714777876569537454216250904037297169 + (-22907556337831963676666055419422704766131 : Int) * 13135311180902559666155453820892506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P01LogArgument.num = (45868714777876569537454216250904037297169 : Int) ∧ q11EdgeS004G019082P01LogArgument.den = (13135311180902559666155453820892506250000 : Nat) := N3.canonical hInt2 (6559980639278970191528264576882232720929) (-22907556337831963676666055419422704766131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 45868714777876569537454216250904037297169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (45868714777876569537454216250904037297169 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 45868714777876569537454216250904037297169 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 13135311180902559666155453820892506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (13135311180902559666155453820892506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 13135311180902559666155453820892506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45868714777876569537454216250904037297169 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P01LogArgument / pow2z (2 : Int)) = N3.frac (45868714777876569537454216250904037297169) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (45868714777876569537454216250904037297169 : Int) * 3 ≤ (4 : Int) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72558834560811246046124612381567988108493 rfl
  have hBridge42 : (q11EdgeS004G019082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt45 : (2 : Int) * 52541244723610238664621815283570025000000 ≤ (45868714777876569537454216250904037297169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32523654886409231283119018185572061891507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 133 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 45868714777876569537454216250904037297169 : Int) - (Nat.log2 13135311180902559666155453820892506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G019082P01LogDown_exact : rdn (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK) = q11EdgeS004G019082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogArgument = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := rfl
  have hInt10 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45868714777876569537454216250904037297169 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK) = N3.frac (45868714777876569537454216250904037297169) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52541244723610238664621815283570025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (959878006596 : Int) * 52541244723610238664621815283570025000000 ≤ (45868714777876569537454216250904037297169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44534379084147666497688012802617726566144 rfl
  have hInt18 : (45868714777876569537454216250904037297169 : Int) * 1099511627776 < ((959878006596 : Int)+1) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8006865639462572166933802480952298433855 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK)) = N3.frac (959878006596) 1099511627776 := root129_rdn_cert (959878006596 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P01LogDown = N3.frac (239969501649) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (959878006596 : Int) * 274877906944 = (239969501649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK)) = q11EdgeS004G019082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P01LogUp_exact : rup (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK) = q11EdgeS004G019082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogArgument = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := rfl
  have hInt10 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45868714777876569537454216250904037297169 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (45868714777876569537454216250904037297169 : Int) * 13135311180902559666155453820892506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK) = N3.frac (45868714777876569537454216250904037297169) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52541244723610238664621815283570025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((959878006597 : Int)-1) * 52541244723610238664621815283570025000000 < (45868714777876569537454216250904037297169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44534379084147666497688012802617726566143 rfl
  have hInt18 : (45868714777876569537454216250904037297169 : Int) * 1099511627776 ≤ (959878006597 : Int) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8006865639462572166933802480952298433856 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK)) = N3.frac (959878006597) 1099511627776 := root129_rup_cert (959878006597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P01LogUp = N3.frac (959878006597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (959878006597 : Int) * 1099511627776 = (959878006597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P01LogArgument / pow2z q11EdgeS004G019082P01LogK)) = q11EdgeS004G019082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P01LogY_exact : logCoordinate q11EdgeS004G019082P01LogDown = q11EdgeS004G019082P01LogY := by
  have hBridge1 : q11EdgeS004G019082P01LogDown = N3.frac (239969501649) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((239969501649 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34908405295 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P01LogDown - (1 : Rat)) = N3.frac (-34908405295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((239969501649 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (514847408593 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P01LogDown + (1 : Rat)) = N3.frac (514847408593) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34908405295 : Int) * 274877906944 * (514847408593 : Int) = (-34908405295 : Int) * 274877906944 * (514847408593 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P01LogDown - (1 : Rat)) / (q11EdgeS004G019082P01LogDown + (1 : Rat))) = N3.frac (-34908405295) (514847408593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P01LogDown = ((q11EdgeS004G019082P01LogDown - (1 : Rat)) / (q11EdgeS004G019082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P01LogDown = N3.frac (-34908405295) (514847408593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt23 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34908405295 : Int) * 514847408593 = (-34908405295 : Int) * 514847408593 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P01LogDown = q11EdgeS004G019082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P01LogH0 : Rat := ((129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476 : Rat) / 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651)
def q11EdgeS004G019082P01LogH1 : Rat := ((163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513 : Rat) / 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699)
def q11EdgeS004G019082P01LogH2 : Rat := ((1849844731838673053186282587982141300207343431008268706189496509955420576 : Rat) / 9218842296104551362085091014624487637302803083477656989953846554080842255)
def q11EdgeS004G019082P01LogH3 : Rat := ((997257307095769989855671330508335871801939941657 : Rat) / 6955835762273824461921419150977395039785712676899)
def q11EdgeS004G019082P01LogH4 : Rat := ((2926713766326362248969364 : Rat) / 26241717559357821533725251)
def q11EdgeS004G019082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P01LogP1 : Rat := ((1218596760239984037025 : Rat) / 265067854134927490239649)
def q11EdgeS004G019082P01LogP2 : Rat := ((1484978064067385139998362416026816570850625 : Rat) / 70260967295695196585064839908862576159451643201)
def q11EdgeS004G019082P01LogP3 : Rat := ((1809589457899958983982611023008352560840030070306899925744390625 : Rat) / 18623923830514245175929476797221187146066268855510418161522922331476449)
def q11EdgeS004G019082P01LogP4 : Rat := ((2205159850761319005478815124536328189279173129823447796650999428692186590436062890625 : Rat) / 4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401)
def q11EdgeS004G019082P01LogP5 : Rat := ((2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625 : Rat) / 1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249)
def q11EdgeS004G019082P01LogP6 : Rat := ((3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625 : Rat) / 346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601)
theorem q11EdgeS004G019082P01LogH6_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 6 0 = q11EdgeS004G019082P01LogH6 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P01LogH5_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 5 1 = q11EdgeS004G019082P01LogH5 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 265067854134927490239649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH6)) = q11EdgeS004G019082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 5 0 q11EdgeS004G019082P01LogH6 q11EdgeS004G019082P01LogH5 q11EdgeS004G019082P01LogH6_exact hBridge32
theorem q11EdgeS004G019082P01LogH4_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 4 2 = q11EdgeS004G019082P01LogH4 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH4 = N3.frac (2926713766326362248969364) (26241717559357821533725251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2915746395484202392636139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (1 : Int) * (2915746395484202392636139 : Int) = (1218596760239984037025 : Int) * 265067854134927490239649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH5) = N3.frac (1218596760239984037025) (2915746395484202392636139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2915746395484202392636139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26241717559357821533725251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2915746395484202392636139 + (1218596760239984037025 : Int) * 9) * (26241717559357821533725251 : Int) = (2926713766326362248969364 : Int) * 9 * 2915746395484202392636139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH5)) = N3.frac (2926713766326362248969364) (26241717559357821533725251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26241717559357821533725251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26241717559357821533725251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2926713766326362248969364 : Int) * 26241717559357821533725251 = (2926713766326362248969364 : Int) * 26241717559357821533725251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH5)) = q11EdgeS004G019082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 4 1 q11EdgeS004G019082P01LogH5 q11EdgeS004G019082P01LogH4 q11EdgeS004G019082P01LogH5_exact hBridge32
theorem q11EdgeS004G019082P01LogH3_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 3 3 = q11EdgeS004G019082P01LogH3 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH3 = N3.frac (997257307095769989855671330508335871801939941657) (6955835762273824461921419150977395039785712676899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH4 = N3.frac (2926713766326362248969364) (26241717559357821533725251) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26241717559357821533725251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (2926713766326362248969364 : Int) * (6955835762273824461921419150977395039785712676899 : Int) = (3566483913795066724040023225850866118266702100 : Int) * 265067854134927490239649 * 26241717559357821533725251 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH4) = N3.frac (3566483913795066724040023225850866118266702100) (6955835762273824461921419150977395039785712676899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6955835762273824461921419150977395039785712676899 + (3566483913795066724040023225850866118266702100 : Int) * 7) * (6955835762273824461921419150977395039785712676899 : Int) = (997257307095769989855671330508335871801939941657 : Int) * 7 * 6955835762273824461921419150977395039785712676899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH4)) = N3.frac (997257307095769989855671330508335871801939941657) (6955835762273824461921419150977395039785712676899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (997257307095769989855671330508335871801939941657 : Int) * 6955835762273824461921419150977395039785712676899 = (997257307095769989855671330508335871801939941657 : Int) * 6955835762273824461921419150977395039785712676899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH4)) = q11EdgeS004G019082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 3 2 q11EdgeS004G019082P01LogH4 q11EdgeS004G019082P01LogH3 q11EdgeS004G019082P01LogH4_exact hBridge32
theorem q11EdgeS004G019082P01LogH2_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 2 4 = q11EdgeS004G019082P01LogH2 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH2 = N3.frac (1849844731838673053186282587982141300207343431008268706189496509955420576) (9218842296104551362085091014624487637302803083477656989953846554080842255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH3 = N3.frac (997257307095769989855671330508335871801939941657) (6955835762273824461921419150977395039785712676899) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6955835762273824461921419150977395039785712676899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1843768459220910272417018202924897527460560616695531397990769310816168451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (997257307095769989855671330508335871801939941657 : Int) * (1843768459220910272417018202924897527460560616695531397990769310816168451 : Int) = (1215254523552556153852877011448754549356562862547461639745439827850425 : Int) * 265067854134927490239649 * 6955835762273824461921419150977395039785712676899 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH3) = N3.frac (1215254523552556153852877011448754549356562862547461639745439827850425) (1843768459220910272417018202924897527460560616695531397990769310816168451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1843768459220910272417018202924897527460560616695531397990769310816168451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9218842296104551362085091014624487637302803083477656989953846554080842255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1843768459220910272417018202924897527460560616695531397990769310816168451 + (1215254523552556153852877011448754549356562862547461639745439827850425 : Int) * 5) * (9218842296104551362085091014624487637302803083477656989953846554080842255 : Int) = (1849844731838673053186282587982141300207343431008268706189496509955420576 : Int) * 5 * 1843768459220910272417018202924897527460560616695531397990769310816168451 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH3)) = N3.frac (1849844731838673053186282587982141300207343431008268706189496509955420576) (9218842296104551362085091014624487637302803083477656989953846554080842255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9218842296104551362085091014624487637302803083477656989953846554080842255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9218842296104551362085091014624487637302803083477656989953846554080842255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1849844731838673053186282587982141300207343431008268706189496509955420576 : Int) * 9218842296104551362085091014624487637302803083477656989953846554080842255 = (1849844731838673053186282587982141300207343431008268706189496509955420576 : Int) * 9218842296104551362085091014624487637302803083477656989953846554080842255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH3)) = q11EdgeS004G019082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 2 3 q11EdgeS004G019082P01LogH3 q11EdgeS004G019082P01LogH2 q11EdgeS004G019082P01LogH3_exact hBridge32
theorem q11EdgeS004G019082P01LogH1_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 1 5 = q11EdgeS004G019082P01LogH1 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH1 = N3.frac (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513) (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH2 = N3.frac (1849844731838673053186282587982141300207343431008268706189496509955420576) (9218842296104551362085091014624487637302803083477656989953846554080842255) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9218842296104551362085091014624487637302803083477656989953846554080842255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (1849844731838673053186282587982141300207343431008268706189496509955420576 : Int) * (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) = (450842959433121806385636989696435792222255010212340104939178256666062447092436738522046165280 : Int) * 265067854134927490239649 * 9218842296104551362085091014624487637302803083477656989953846554080842255 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH2) = N3.frac (450842959433121806385636989696435792222255010212340104939178256666062447092436738522046165280) (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 + (450842959433121806385636989696435792222255010212340104939178256666062447092436738522046165280 : Int) * 3) * (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) = (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513 : Int) * 3 * 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH2)) = N3.frac (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513) (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513 : Int) * 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 = (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513 : Int) * 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH2)) = q11EdgeS004G019082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 1 4 q11EdgeS004G019082P01LogH2 q11EdgeS004G019082P01LogH1 q11EdgeS004G019082P01LogH2_exact hBridge32
theorem q11EdgeS004G019082P01LogH0_exact : hsum (q11EdgeS004G019082P01LogY ^ 2) 0 6 = q11EdgeS004G019082P01LogH0 := by
  have hBridge1 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt2 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge6 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge8 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P01LogH0 = N3.frac (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476) (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P01LogH1 = N3.frac (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513) (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699) := rfl
  have hInt19 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1218596760239984037025 : Int) * (163358759295215871346997788384534947809992238178415461643942234924883965808298933097989360536513 : Int) * (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) = (199068454833973438863089489227265475378292986922005003445183755809614744783118462729034242477122480149930609656393825 : Int) * 265067854134927490239649 * 488723749007348248621836454184515536053309949504609364617009170004653710083619489078401943113699 := rfl
  have hBridge23 : ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH1) = N3.frac (199068454833973438863089489227265475378292986922005003445183755809614744783118462729034242477122480149930609656393825) (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 + (199068454833973438863089489227265475378292986922005003445183755809614744783118462729034242477122480149930609656393825 : Int) * 1) * (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) = (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476 : Int) * 1 * 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH1)) = N3.frac (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476) (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476 : Int) * 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 = (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476 : Int) * 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P01LogY ^ 2) * q11EdgeS004G019082P01LogH1)) = q11EdgeS004G019082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 0 5 q11EdgeS004G019082P01LogH1 q11EdgeS004G019082P01LogH0 q11EdgeS004G019082P01LogH1_exact hBridge32
theorem q11EdgeS004G019082P01LogP0_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P01LogP0 := by
  have hBridge1 : q11EdgeS004G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P01LogP1_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P01LogP1 := by
  have hBridge1 : q11EdgeS004G019082P01LogP1 = N3.frac (1218596760239984037025) (265067854134927490239649) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1218596760239984037025 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 1 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP0 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1218596760239984037025 : Int) * 265067854134927490239649 = (1218596760239984037025 : Int) * 265067854134927490239649 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP0 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 0 q11EdgeS004G019082P01LogP0 q11EdgeS004G019082P01LogP1 q11EdgeS004G019082P01LogP0_exact hBridge19
theorem q11EdgeS004G019082P01LogP2_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P01LogP2 := by
  have hBridge1 : q11EdgeS004G019082P01LogP2 = N3.frac (1484978064067385139998362416026816570850625) (70260967295695196585064839908862576159451643201) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP1 = N3.frac (1218596760239984037025) (265067854134927490239649) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70260967295695196585064839908862576159451643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1218596760239984037025 : Int) * (1218596760239984037025 : Int) * (70260967295695196585064839908862576159451643201 : Int) = (1484978064067385139998362416026816570850625 : Int) * 265067854134927490239649 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP1 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (1484978064067385139998362416026816570850625) (70260967295695196585064839908862576159451643201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70260967295695196585064839908862576159451643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70260967295695196585064839908862576159451643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1484978064067385139998362416026816570850625 : Int) * 70260967295695196585064839908862576159451643201 = (1484978064067385139998362416026816570850625 : Int) * 70260967295695196585064839908862576159451643201 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP1 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 1 q11EdgeS004G019082P01LogP1 q11EdgeS004G019082P01LogP2 q11EdgeS004G019082P01LogP1_exact hBridge19
theorem q11EdgeS004G019082P01LogP3_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P01LogP3 := by
  have hBridge1 : q11EdgeS004G019082P01LogP3 = N3.frac (1809589457899958983982611023008352560840030070306899925744390625) (18623923830514245175929476797221187146066268855510418161522922331476449) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP2 = N3.frac (1484978064067385139998362416026816570850625) (70260967295695196585064839908862576159451643201) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (70260967295695196585064839908862576159451643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18623923830514245175929476797221187146066268855510418161522922331476449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1484978064067385139998362416026816570850625 : Int) * (1218596760239984037025 : Int) * (18623923830514245175929476797221187146066268855510418161522922331476449 : Int) = (1809589457899958983982611023008352560840030070306899925744390625 : Int) * 70260967295695196585064839908862576159451643201 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP2 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (1809589457899958983982611023008352560840030070306899925744390625) (18623923830514245175929476797221187146066268855510418161522922331476449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18623923830514245175929476797221187146066268855510418161522922331476449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18623923830514245175929476797221187146066268855510418161522922331476449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1809589457899958983982611023008352560840030070306899925744390625 : Int) * 18623923830514245175929476797221187146066268855510418161522922331476449 = (1809589457899958983982611023008352560840030070306899925744390625 : Int) * 18623923830514245175929476797221187146066268855510418161522922331476449 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP2 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 2 q11EdgeS004G019082P01LogP2 q11EdgeS004G019082P01LogP3 q11EdgeS004G019082P01LogP2_exact hBridge19
theorem q11EdgeS004G019082P01LogP4_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P01LogP4 := by
  have hBridge1 : q11EdgeS004G019082P01LogP4 = N3.frac (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625) (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP3 = N3.frac (1809589457899958983982611023008352560840030070306899925744390625) (18623923830514245175929476797221187146066268855510418161522922331476449) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (18623923830514245175929476797221187146066268855510418161522922331476449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1809589457899958983982611023008352560840030070306899925744390625 : Int) * (1218596760239984037025 : Int) * (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 : Int) = (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625 : Int) * 18623923830514245175929476797221187146066268855510418161522922331476449 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP3 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625) (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625 : Int) * 4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 = (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625 : Int) * 4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP3 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 3 q11EdgeS004G019082P01LogP3 q11EdgeS004G019082P01LogP4 q11EdgeS004G019082P01LogP3_exact hBridge19
theorem q11EdgeS004G019082P01LogP5_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P01LogP5 := by
  have hBridge1 : q11EdgeS004G019082P01LogP5 = N3.frac (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625) (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP4 = N3.frac (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625) (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2205159850761319005478815124536328189279173129823447796650999428692186590436062890625 : Int) * (1218596760239984037025 : Int) * (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 : Int) = (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625 : Int) * 4936603525326749986079156102873894303568787368733427925424335050552057677612318071499009526401 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP4 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625) (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625 : Int) * 1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 = (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625 : Int) * 1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP4 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 4 q11EdgeS004G019082P01LogP4 q11EdgeS004G019082P01LogP5 q11EdgeS004G019082P01LogP4_exact hBridge19
theorem q11EdgeS004G019082P01LogP6_exact : (q11EdgeS004G019082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P01LogP6 := by
  have hBridge1 : q11EdgeS004G019082P01LogP6 = N3.frac (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625) (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601) := rfl
  have hBridge2 : q11EdgeS004G019082P01LogP5 = N3.frac (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625) (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249) := rfl
  have hBridge3 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hInt4 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge8 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge10 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge9.trans hBridge8
  have hInt11 : (1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2687200649949030036674054214047630180452123281615437149476982182310797734319352779719276002638978525390625 : Int) * (1218596760239984037025 : Int) * (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 : Int) = (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625 : Int) * 1308534903173279791585073686040012177362643035015936856218762764429825426078949722482870359139785719854041797482473249 * 265067854134927490239649 := rfl
  have hBridge15 : (q11EdgeS004G019082P01LogP5 * (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625) (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625 : Int) * 346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 = (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625 : Int) * 346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 := rfl
  have hBridge19 : (q11EdgeS004G019082P01LogP5 * (q11EdgeS004G019082P01LogY ^ 2)) = q11EdgeS004G019082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01LogY ^ 2) 5 q11EdgeS004G019082P01LogP5 q11EdgeS004G019082P01LogP6 q11EdgeS004G019082P01LogP5_exact hBridge19
def q11EdgeS004G019082P01LogPositive : QI := ⟨((10741534327 : Rat) / 8589934592), ((687458196929 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P01LogPositive_exact : logPos q11EdgeS004G019082P01LogArgument q11EdgeS004G019082P01LogK = q11EdgeS004G019082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P01LogArgument q11EdgeS004G019082P01LogK q11EdgeS004G019082P01LogDown q11EdgeS004G019082P01LogUp q11EdgeS004G019082P01LogY q11EdgeS004G019082P01LogH0 q11EdgeS004G019082P01LogP6 q11EdgeS004G019082P01LogPositive
    q11EdgeS004G019082P01LogDown_exact q11EdgeS004G019082P01LogUp_exact q11EdgeS004G019082P01LogY_exact q11EdgeS004G019082P01LogH0_exact q11EdgeS004G019082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01LogDown = N3.frac (239969501649) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G019082P01LogUp = N3.frac (959878006597) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P01LogY = N3.frac (-34908405295) (514847408593) := rfl
  have hBridge7 : q11EdgeS004G019082P01LogH0 = N3.frac (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476) (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651) := rfl
  have hBridge8 : q11EdgeS004G019082P01LogP6 = N3.frac (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625) (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (239969501649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239969501648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (514847408593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514847408592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34908405295 : Int) * 1 < (0 : Int) * 514847408593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34908405294 rfl
  have hBridge16 : q11EdgeS004G019082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P01LogY) = N3.frac (34908405295) (514847408593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34908405295) (514847408593))
  have hInt18 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34908405295 : Int) * (129744023868988672805785384407188471034279953453499753769102697434362331926599140988533199797315908745700068560421245476 : Int) * (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) = (-4529156969822810572068501019673508458316012453648504340754540810516476942775041004626563886087915595646133081816472033004893195420 : Int) * 514847408593 * 129544955414154699366922294917961205558901660466577748765657513678552717181816022525804165554838786265550137950764851651 := rfl
  have hBridge22 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0) = N3.frac (-4529156969822810572068501019673508458316012453648504340754540810516476942775041004626563886087915595646133081816472033004893195420) (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4529156969822810572068501019673508458316012453648504340754540810516476942775041004626563886087915595646133081816472033004893195420 : Int) * (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) = (-9058313939645621144137002039347016916632024907297008681509081621032953885550082009253127772175831191292266163632944066009786390840 : Int) * 1 * 66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) = N3.frac (-9058313939645621144137002039347016916632024907297008681509081621032953885550082009253127772175831191292266163632944066009786390840) (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178575101093329107723163156418981820421562327464241553713462642027280588671543119677797018897844359152760247600018921853490752713472373830529918382421393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34908405295 : Int) * (3274614006142667428104655729986811957938036522436269061191349752633311983481843886193085117023798082074099979520523652587890625 : Int) * (178575101093329107723163156418981820421562327464241553713462642027280588671543119677797018897844359152760247600018921853490752713472373830529918382421393 : Int) = (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 514847408593 * 346850538844796394873175498747366228683381375506500361050876511209144161651330741124286459282596774378983297500221320791537343204592241649601 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) = N3.frac (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375) (178575101093329107723163156418981820421562327464241553713462642027280588671543119677797018897844359152760247600018921853490752713472373830529918382421393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (514847408593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34908405295 : Int) * (-34908405295 : Int) * (265067854134927490239649 : Int) = (1218596760239984037025 : Int) * 514847408593 * 514847408593 := rfl
  have hBridge37 : (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) = N3.frac (1218596760239984037025) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P01LogY ^ 2) = (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogY) := pow_two q11EdgeS004G019082P01LogY
  have hBridge39 : (q11EdgeS004G019082P01LogY ^ 2) = N3.frac (1218596760239984037025) (265067854134927490239649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 265067854134927490239649 - (1218596760239984037025 : Int) * 1) * (265067854134927490239649 : Int) = (263849257374687506202624 : Int) * 1 * 265067854134927490239649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2)) = N3.frac (263849257374687506202624) (265067854134927490239649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (178575101093329107723163156418981820421562327464241553713462642027280588671543119677797018897844359152760247600018921853490752713472373830529918382421393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (265067854134927490239649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (177754137569245618013864874985608314297419211924723708074424107218255532780450650921670124293902044451861397391501257283258202071798069640654771053395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (263849257374687506202624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 265067854134927490239649 * (177754137569245618013864874985608314297419211924723708074424107218255532780450650921670124293902044451861397391501257283258202071798069640654771053395968 : Int) = (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 178575101093329107723163156418981820421562327464241553713462642027280588671543119677797018897844359152760247600018921853490752713472373830529918382421393 * (263849257374687506202624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))) = N3.frac (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375) (177754137569245618013864874985608314297419211924723708074424107218255532780450650921670124293902044451861397391501257283258202071798069640654771053395968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (177754137569245618013864874985608314297419211924723708074424107218255532780450650921670124293902044451861397391501257283258202071798069640654771053395968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * (88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 : Int) = (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 1 * 177754137569245618013864874985608314297419211924723708074424107218255532780450650921670124293902044451861397391501257283258202071798069640654771053395968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2)))) = N3.frac (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375) (88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G019082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((959878006597 : Int) * 274877906944 - (239969501649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (959878006596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (239969501649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (959878006596 : Int) = (1 : Int) * 1099511627776 * (239969501649 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) / q11EdgeS004G019082P01LogDown) = N3.frac (1) (959878006596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9058313939645621144137002039347016916632024907297008681509081621032953885550082009253127772175831191292266163632944066009786390840 : Int) * 88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 - (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043) * (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) = (-132779411446794426462099911581146417941291234419169765127039284639221800395554452349267046646894935600029553234637949804556101135728981262018557533762245 : Int) * 66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 * 88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) = N3.frac (-132779411446794426462099911581146417941291234419169765127039284639221800395554452349267046646894935600029553234637949804556101135728981262018557533762245) (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-132779411446794426462099911581146417941291234419169765127039284639221800395554452349267046646894935600029553234637949804556101135728981262018557533762245 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824) * (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Int) = (582946853986771263171787051034900895459607045422706123426647594907905199583431532674976045128211815141739211960637869231720672976199068904131162436863180946328517739383 : Int) * 977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogK : Rat) * L2.lo)) = N3.frac (582946853986771263171787051034900895459607045422706123426647594907905199583431532674976045128211815141739211960637869231720672976199068904131162436863180946328517739383) (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9058313939645621144137002039347016916632024907297008681509081621032953885550082009253127772175831191292266163632944066009786390840 : Int) * 88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 + (114311552911111854172672595898823716832653471421717641195736792713021648237564551653146069891499247609286356307453639435171861546630859375 : Int) * 66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043) * (325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608 : Int) = (-44259803815597303869311955706784873048060486765799815583556002283705164728704921957668606742252855462163980083730181834905779051887135827021510551618665 : Int) * 66695884591273272040672921200508820212906706114542309239154575351162317243796805219096789109313501140703888473464947294825427637043 * 88877068784622809006932437492804157148709605962361854037212053609127766390225325460835062146951022225930698695750628641629101035899034820327385526697984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) = N3.frac (-44259803815597303869311955706784873048060486765799815583556002283705164728704921957668606742252855462163980083730181834905779051887135827021510551618665) (325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (959878006596 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44259803815597303869311955706784873048060486765799815583556002283705164728704921957668606742252855462163980083730181834905779051887135827021510551618665 : Int) * 959878006596 + (1 : Int) * 325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608) * (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) = (-132779411445773399099145435012217369798798454283625302537828744813104871808080953008473609960855267457129769739508476543246889822564024790467858790337851 : Int) * 325882585543616966358752270806948576211935221861993464803110863233468476764159526689728561205487081495079228551085638352640037131629794341200413597892608 * 959878006596 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) / q11EdgeS004G019082P01LogDown)) = N3.frac (-132779411445773399099145435012217369798798454283625302537828744813104871808080953008473609960855267457129769739508476543246889822564024790467858790337851) (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-132779411445773399099145435012217369798798454283625302537828744813104871808080953008473609960855267457129769739508476543246889822564024790467858790337851 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824) * (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Int) = (582946853987258126958918251864497772529388012067177365399800781304164931532423386637013249654457230496962941505450260393772678116728448892642504946235020834923718507657 : Int) * 977647756630850899076256812420845728635805665585980394409332589700405430292478580069185683616461244485237685653256915057920111394889383023601240793677824 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) / q11EdgeS004G019082P01LogDown)) + ((q11EdgeS004G019082P01LogK : Rat) * L2.hi)) = N3.frac (582946853987258126958918251864497772529388012067177365399800781304164931532423386637013249654457230496962941505450260393772678116728448892642504946235020834923718507657) (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1374916393856 : Int) * 466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 ≤ (582946853986771263171787051034900895459607045422706123426647594907905199583431532674976045128211815141739211960637869231720672976199068904131162436863180946328517739383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102368519984257949896352760222306139709761370016057821311105881917961750141470783081746262041411250081253544293815903248937749125075038126866247426896630478294071902208 rfl
  have hInt115 : (582946853986771263171787051034900895459607045422706123426647594907905199583431532674976045128211815141739211960637869231720672976199068904131162436863180946328517739383 : Int) * 1099511627776 < ((1374916393856 : Int)+1) * 466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363810258011257348506555952365453702512359709231407500424911626445955328969856664842479394285102633740824056973644402469446093054647453625568121085103369521705928097791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogK : Rat) * L2.lo))) = N3.frac (1374916393856) 1099511627776 := root129_rdn_cert (1374916393856 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1374916393858 : Int)-1) * 466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 < (582946853987258126958918251864497772529388012067177365399800781304164931532423386637013249654457230496962941505450260393772678116728448892642504946235020834923718507657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171502137082557236921067952515586072532976223490626565527765606871511022993744992882252156594165502737431686148991969958732128465498927892928090080252325144765589880831 rfl
  have hInt119 : (582946853987258126958918251864497772529388012067177365399800781304164931532423386637013249654457230496962941505450260393772678116728448892642504946235020834923718507657 : Int) * 1099511627776 ≤ (1374916393858 : Int) * 466178777995515298402908712587759842222121079247465321736017508363917079111327447924225656326513883822077601267460305718383842179722491752434368512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294676640912958061481840760072173769689144855756838756208251901492406056117582455041973499732348381084645915118468335759651713714223563859506278431747674855234410119168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) / q11EdgeS004G019082P01LogDown)) + ((q11EdgeS004G019082P01LogK : Rat) * L2.hi))) = N3.frac (1374916393858) 1099511627776 := root129_rup_cert (1374916393858 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P01LogPositive.lo = N3.frac (10741534327) (8589934592) := rfl
  have hBridge122 : q11EdgeS004G019082P01LogPositive.hi = N3.frac (687458196929) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1374916393856 : Int) * 8589934592 = (10741534327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogK : Rat) * L2.lo))) = q11EdgeS004G019082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1374916393858 : Int) * 549755813888 = (687458196929 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P01LogY * q11EdgeS004G019082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P01LogY) * q11EdgeS004G019082P01LogP6) / ((1 : Rat) - (q11EdgeS004G019082P01LogY ^ 2))))) + ((q11EdgeS004G019082P01LogUp - q11EdgeS004G019082P01LogDown) / q11EdgeS004G019082P01LogDown)) + ((q11EdgeS004G019082P01LogK : Rat) * L2.hi))) = q11EdgeS004G019082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P01LogValue : QI := ⟨((10741534327 : Rat) / 8589934592), ((687458196929 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P01LogValue_exact : logI q11EdgeS004G019082P01LogArgument = q11EdgeS004G019082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P01LogArgument q11EdgeS004G019082P01LogK q11EdgeS004G019082P01LogPositive q11EdgeS004G019082P01LogValue q11EdgeS004G019082P01LogK_exact q11EdgeS004G019082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01LogArgument = N3.frac (45868714777876569537454216250904037297169) (13135311180902559666155453820892506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13135311180902559666155453820892506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13135311180902559666155453820892506249999 rfl
  have hInt7 : (0 : Int) * 13135311180902559666155453820892506250000 < (45868714777876569537454216250904037297169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45868714777876569537454216250904037297168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P01LogPositive.lo = N3.frac (10741534327) (8589934592) := rfl
  have hBridge10 : q11EdgeS004G019082P01LogPositive.hi = N3.frac (687458196929) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G019082P01LogValue.lo = N3.frac (10741534327) (8589934592) := rfl
  have hBridge12 : q11EdgeS004G019082P01LogValue.hi = N3.frac (687458196929) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10741534327 : Int) * 8589934592 = (10741534327 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS004G019082P01LogPositive.lo = q11EdgeS004G019082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (687458196929 : Int) * 549755813888 = (687458196929 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G019082P01LogPositive.hi = q11EdgeS004G019082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P01AtanMagnitude : Rat := ((195467150881548190487 : Rat) / 87528896395000000000)
def q11EdgeS004G019082P01AtanReduced : Rat := ((87528896395000000000 : Rat) / 195467150881548190487)
def q11EdgeS004G019082P01AtanRatio : Rat := ((-20409358091548190487 : Rat) / 478463198158096380974)
def q11EdgeS004G019082P01AtanDown : Rat := ((-23450420663 : Rat) / 549755813888)
def q11EdgeS004G019082P01AtanUp : Rat := ((-46900841325 : Rat) / 1099511627776)
def q11EdgeS004G019082P01AtanIndex : Nat := 2
theorem q11EdgeS004G019082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P01AtanArgument = q11EdgeS004G019082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P01AtanArgument = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt5 : (0 : Int) * 87528896395000000000 ≤ (195467150881548190487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195467150881548190487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P01AtanMagnitude = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hInt8 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195467150881548190487 : Int) * 87528896395000000000 = (195467150881548190487 : Int) * 87528896395000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P01AtanArgument = q11EdgeS004G019082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P01AtanMagnitude = q11EdgeS004G019082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P01AtanMagnitude = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt5 : (1 : Int) * 87528896395000000000 < (195467150881548190487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107938254486548190486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87528896395000000000 * (195467150881548190487 : Int) = (87528896395000000000 : Int) * 1 * (195467150881548190487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P01AtanMagnitude) = N3.frac (87528896395000000000) (195467150881548190487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P01AtanReduced = N3.frac (87528896395000000000) (195467150881548190487) := rfl
  have hInt14 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87528896395000000000 : Int) * 195467150881548190487 = (87528896395000000000 : Int) * 195467150881548190487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P01AtanMagnitude) = q11EdgeS004G019082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P01AtanIndex_exact : atIdx q11EdgeS004G019082P01AtanReduced = q11EdgeS004G019082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P01AtanReduced = N3.frac (87528896395000000000) (195467150881548190487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (195467150881548190487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195467150881548190486 rfl
  have hInt12 : (1 : Int) * 195467150881548190487 ≤ (87528896395000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 504764020278451809513 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (195467150881548190487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195467150881548190486 rfl
  have hInt24 : (3 : Int) * 195467150881548190487 ≤ (87528896395000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113829718515355428539 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (195467150881548190487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195467150881548190486 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (87528896395000000000 : Int) * 8 < (5 : Int) * 195467150881548190487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277104583247740952434 rfl
  have hBridge37 : q11EdgeS004G019082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G019082P01AtanIndex]
theorem q11EdgeS004G019082P01AtanRatio_exact : (q11EdgeS004G019082P01AtanReduced - (q11EdgeS004G019082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P01AtanReduced * ((q11EdgeS004G019082P01AtanIndex : Rat) / 4)) = q11EdgeS004G019082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P01AtanReduced = N3.frac (87528896395000000000) (195467150881548190487) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G019082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390934301763096380974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87528896395000000000 : Int) * 2 - (1 : Int) * 195467150881548190487) * (390934301763096380974 : Int) = (-20409358091548190487 : Int) * 195467150881548190487 * 2 := rfl
  have hBridge16 : (q11EdgeS004G019082P01AtanReduced - ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-20409358091548190487) (390934301763096380974) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87528896395000000000 : Int) * (1 : Int) * (195467150881548190487 : Int) = (43764448197500000000 : Int) * 195467150881548190487 * 2 := rfl
  have hBridge22 : (q11EdgeS004G019082P01AtanReduced * ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (195467150881548190487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 195467150881548190487 + (43764448197500000000 : Int) * 1) * (195467150881548190487 : Int) = (239231599079048190487 : Int) * 1 * 195467150881548190487 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P01AtanReduced * ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (239231599079048190487) (195467150881548190487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (390934301763096380974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195467150881548190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (478463198158096380974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239231599079048190487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-20409358091548190487 : Int) * 195467150881548190487 * (478463198158096380974 : Int) = (-20409358091548190487 : Int) * 390934301763096380974 * (239231599079048190487 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P01AtanReduced - ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P01AtanReduced * ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-20409358091548190487) (478463198158096380974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P01AtanRatio = N3.frac (-20409358091548190487) (478463198158096380974) := rfl
  have hInt35 : (478463198158096380974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (478463198158096380974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-20409358091548190487 : Int) * 478463198158096380974 = (-20409358091548190487 : Int) * 478463198158096380974 := rfl
  have hBridge38 : ((q11EdgeS004G019082P01AtanReduced - ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P01AtanReduced * ((q11EdgeS004G019082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P01AtanDown_exact : rdn q11EdgeS004G019082P01AtanRatio = q11EdgeS004G019082P01AtanDown := by
  have hBridge1 : q11EdgeS004G019082P01AtanRatio = N3.frac (-20409358091548190487) (478463198158096380974) := rfl
  have hInt2 : 0 < (478463198158096380974 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-46900841326 : Int) * 478463198158096380974 ≤ (-20409358091548190487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41946075967731164612 rfl
  have hInt4 : (-20409358091548190487 : Int) * 1099511627776 < ((-46900841326 : Int)+1) * 478463198158096380974 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436517122190365216361 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P01AtanRatio) = N3.frac (-46900841326) 1099511627776 := root129_rdn_cert (-46900841326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46900841326 : Int) * 549755813888 = (-23450420663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P01AtanRatio) = q11EdgeS004G019082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P01AtanUp_exact : rup q11EdgeS004G019082P01AtanRatio = q11EdgeS004G019082P01AtanUp := by
  have hBridge1 : q11EdgeS004G019082P01AtanRatio = N3.frac (-20409358091548190487) (478463198158096380974) := rfl
  have hInt2 : 0 < (478463198158096380974 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-46900841325 : Int)-1) * 478463198158096380974 < (-20409358091548190487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41946075967731164611 rfl
  have hInt4 : (-20409358091548190487 : Int) * 1099511627776 ≤ (-46900841325 : Int) * 478463198158096380974 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436517122190365216362 rfl
  have hBridge5 : (rup q11EdgeS004G019082P01AtanRatio) = N3.frac (-46900841325) 1099511627776 := root129_rup_cert (-46900841325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P01AtanUp = N3.frac (-46900841325) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-46900841325 : Int) * 1099511627776 = (-46900841325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P01AtanRatio) = q11EdgeS004G019082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P01AtanH0 : Rat := ((8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G019082P01AtanH1 : Rat := ((9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G019082P01AtanH2 : Rat := ((19106811162216665395557869779845315959567783320590364060977547314910760437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G019082P01AtanH3 : Rat := ((9030262740847210433208038166020589509740329938335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G019082P01AtanH4 : Rat := ((3319596703876785314205863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G019082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P01AtanP1 : Rat := ((549922229271657359569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G019082P01AtanP2 : Rat := ((302414458247109282470675639610000955865761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G019082P01AtanP3 : Rat := ((166304433043230882645763878673306337269733002497327735672817009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G019082P01AtanP4 : Rat := ((91454504556892603511339546376095703834623817313963278944760879949700099353052109121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G019082P01AtanP5 : Rat := ((50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G019082P01AtanP6 : Rat := ((27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G019082P01AtanH6_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 6 0 = q11EdgeS004G019082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P01AtanH5_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 5 1 = q11EdgeS004G019082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-549922229271657359569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH6)) = q11EdgeS004G019082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 5 0 q11EdgeS004G019082P01AtanH6 q11EdgeS004G019082P01AtanH5 q11EdgeS004G019082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9d4d14af267358ae : q11EdgeS004G019082P01AtanH4 = N3.frac (3319596703876785314205863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanH4_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 4 2 = q11EdgeS004G019082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH4 = N3.frac (3319596703876785314205863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d4d14af267358ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-549922229271657359569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-549922229271657359569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH5) = N3.frac (-549922229271657359569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-549922229271657359569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319596703876785314205863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH5)) = N3.frac (3319596703876785314205863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319596703876785314205863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319596703876785314205863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH5)) = q11EdgeS004G019082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 4 1 q11EdgeS004G019082P01AtanH5 q11EdgeS004G019082P01AtanH4 q11EdgeS004G019082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_998d67eeb1de5ca4 : q11EdgeS004G019082P01AtanH3 = N3.frac (9030262740847210433208038166020589509740329938335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanH3_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 3 3 = q11EdgeS004G019082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH3 = N3.frac (9030262740847210433208038166020589509740329938335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_998d67eeb1de5ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH4 = N3.frac (3319596703876785314205863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9d4d14af267358ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-549922229271657359569 : Int) * (3319596703876785314205863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1825520019678767596751676630201667768678953047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH4) = N3.frac (-1825520019678767596751676630201667768678953047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1825520019678767596751676630201667768678953047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9030262740847210433208038166020589509740329938335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH4)) = N3.frac (9030262740847210433208038166020589509740329938335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9030262740847210433208038166020589509740329938335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9030262740847210433208038166020589509740329938335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH4)) = q11EdgeS004G019082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 3 2 q11EdgeS004G019082P01AtanH4 q11EdgeS004G019082P01AtanH3 q11EdgeS004G019082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f06d666e43e82b8a : q11EdgeS004G019082P01AtanH2 = N3.frac (19106811162216665395557869779845315959567783320590364060977547314910760437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanH2_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 2 4 = q11EdgeS004G019082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH2 = N3.frac (19106811162216665395557869779845315959567783320590364060977547314910760437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f06d666e43e82b8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH3 = N3.frac (9030262740847210433208038166020589509740329938335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_998d67eeb1de5ca4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-549922229271657359569 : Int) * (9030262740847210433208038166020589509740329938335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4965942217355484642254694077319718925338150053189493986593966692177615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH3) = N3.frac (-4965942217355484642254694077319718925338150053189493986593966692177615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4965942217355484642254694077319718925338150053189493986593966692177615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19106811162216665395557869779845315959567783320590364060977547314910760437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH3)) = N3.frac (19106811162216665395557869779845315959567783320590364060977547314910760437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19106811162216665395557869779845315959567783320590364060977547314910760437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19106811162216665395557869779845315959567783320590364060977547314910760437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH3)) = q11EdgeS004G019082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 2 3 q11EdgeS004G019082P01AtanH3 q11EdgeS004G019082P01AtanH2 q11EdgeS004G019082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c88d4bc9c2dbcb69 : q11EdgeS004G019082P01AtanH1 = N3.frac (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanH1_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 1 5 = q11EdgeS004G019082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH1 = N3.frac (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c88d4bc9c2dbcb69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH2 = N3.frac (19106811162216665395557869779845315959567783320590364060977547314910760437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f06d666e43e82b8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-549922229271657359569 : Int) * (19106811162216665395557869779845315959567783320590364060977547314910760437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-10507260188598775085383625906269499273825907147076794179684162069438282928162476996181328571653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH2) = N3.frac (-10507260188598775085383625906269499273825907147076794179684162069438282928162476996181328571653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-10507260188598775085383625906269499273825907147076794179684162069438282928162476996181328571653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH2)) = N3.frac (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH2)) = q11EdgeS004G019082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 1 4 q11EdgeS004G019082P01AtanH2 q11EdgeS004G019082P01AtanH1 q11EdgeS004G019082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b022d77d731fe398 : q11EdgeS004G019082P01AtanH0 = N3.frac (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanH0_exact : hsum (-q11EdgeS004G019082P01AtanDown ^ 2) 0 6 = q11EdgeS004G019082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge8 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (-549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P01AtanH0 = N3.frac (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b022d77d731fe398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P01AtanH1 = N3.frac (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c88d4bc9c2dbcb69
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-549922229271657359569 : Int) * (9626465499532694760720280712475889455281344887079227695229819966972217120496211879552729649599227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5293807367509718160777044876994960952945591208416822047806496723699938368834145713395693842208061065833607585883453163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH1) = N3.frac (-5293807367509718160777044876994960952945591208416822047806496723699938368834145713395693842208061065833607585883453163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5293807367509718160777044876994960952945591208416822047806496723699938368834145713395693842208061065833607585883453163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH1)) = N3.frac (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P01AtanDown ^ 2)) * q11EdgeS004G019082P01AtanH1)) = q11EdgeS004G019082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P01AtanDown ^ 2) 0 5 q11EdgeS004G019082P01AtanH1 q11EdgeS004G019082P01AtanH0 q11EdgeS004G019082P01AtanH1_exact hBridge33
theorem q11EdgeS004G019082P01AtanP0_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2743e6621f9f26d : q11EdgeS004G019082P01AtanP1 = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP1_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP1 = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2743e6621f9f26d
  have hBridge2 : q11EdgeS004G019082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP0 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (549922229271657359569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (549922229271657359569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP0 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 0 q11EdgeS004G019082P01AtanP0 q11EdgeS004G019082P01AtanP1 q11EdgeS004G019082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62468cdc09f6baf5 : q11EdgeS004G019082P01AtanP2 = N3.frac (302414458247109282470675639610000955865761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP2_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP2 = N3.frac (302414458247109282470675639610000955865761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62468cdc09f6baf5
  have hBridge2 : q11EdgeS004G019082P01AtanP1 = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b2743e6621f9f26d
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (549922229271657359569 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (302414458247109282470675639610000955865761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP1 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (302414458247109282470675639610000955865761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302414458247109282470675639610000955865761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (302414458247109282470675639610000955865761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP1 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 1 q11EdgeS004G019082P01AtanP1 q11EdgeS004G019082P01AtanP2 q11EdgeS004G019082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d09f3d6ee09c28ba : q11EdgeS004G019082P01AtanP3 = N3.frac (166304433043230882645763878673306337269733002497327735672817009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP3_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP3 = N3.frac (166304433043230882645763878673306337269733002497327735672817009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d09f3d6ee09c28ba
  have hBridge2 : q11EdgeS004G019082P01AtanP2 = N3.frac (302414458247109282470675639610000955865761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_62468cdc09f6baf5
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302414458247109282470675639610000955865761 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (166304433043230882645763878673306337269733002497327735672817009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP2 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (166304433043230882645763878673306337269733002497327735672817009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166304433043230882645763878673306337269733002497327735672817009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (166304433043230882645763878673306337269733002497327735672817009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP2 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 2 q11EdgeS004G019082P01AtanP2 q11EdgeS004G019082P01AtanP3 q11EdgeS004G019082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_efe2bf7978084b5f : q11EdgeS004G019082P01AtanP4 = N3.frac (91454504556892603511339546376095703834623817313963278944760879949700099353052109121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP4_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP4 = N3.frac (91454504556892603511339546376095703834623817313963278944760879949700099353052109121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efe2bf7978084b5f
  have hBridge2 : q11EdgeS004G019082P01AtanP3 = N3.frac (166304433043230882645763878673306337269733002497327735672817009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d09f3d6ee09c28ba
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166304433043230882645763878673306337269733002497327735672817009 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (91454504556892603511339546376095703834623817313963278944760879949700099353052109121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP3 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (91454504556892603511339546376095703834623817313963278944760879949700099353052109121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91454504556892603511339546376095703834623817313963278944760879949700099353052109121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (91454504556892603511339546376095703834623817313963278944760879949700099353052109121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP3 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 3 q11EdgeS004G019082P01AtanP3 q11EdgeS004G019082P01AtanP4 q11EdgeS004G019082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91df413b19694f78 : q11EdgeS004G019082P01AtanP5 = N3.frac (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP5_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP5 = N3.frac (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91df413b19694f78
  have hBridge2 : q11EdgeS004G019082P01AtanP4 = N3.frac (91454504556892603511339546376095703834623817313963278944760879949700099353052109121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_efe2bf7978084b5f
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91454504556892603511339546376095703834623817313963278944760879949700099353052109121 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP4 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP4 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 4 q11EdgeS004G019082P01AtanP4 q11EdgeS004G019082P01AtanP5 q11EdgeS004G019082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9fae7fb67970f160 : q11EdgeS004G019082P01AtanP6 = N3.frac (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanP6_exact : (q11EdgeS004G019082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P01AtanP6 = N3.frac (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9fae7fb67970f160
  have hBridge2 : q11EdgeS004G019082P01AtanP5 = N3.frac (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91df413b19694f78
  have hBridge3 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23450420663 : Int) * (-23450420663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (549922229271657359569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P01AtanDown ^ 2) = (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanDown) := pow_two q11EdgeS004G019082P01AtanDown
  have hBridge10 : (q11EdgeS004G019082P01AtanDown ^ 2) = N3.frac (549922229271657359569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50292865022861327065185593128387940888800558516742013633362361206699639770972396324638651794077321528849 : Int) * (549922229271657359569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P01AtanP5 * (q11EdgeS004G019082P01AtanDown ^ 2)) = N3.frac (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P01AtanP5 * (q11EdgeS004G019082P01AtanDown ^ 2)) = q11EdgeS004G019082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P01AtanDown ^ 2) 5 q11EdgeS004G019082P01AtanP5 q11EdgeS004G019082P01AtanP6 q11EdgeS004G019082P01AtanP5_exact hBridge19
def q11EdgeS004G019082P01AtanSeries : QI := ⟨((-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687 : Rat) / (45045 * 2 ^ 507)), ((-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G019082P01AtanShifted : QI := ⟨((757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089 : Rat) / (4295825958251953125 * 2 ^ 507)), ((151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G019082P01AtanPositive : QI := ⟨((413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Rat) / (859165191650390625 * 2 ^ 507)), ((2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G019082P01AtanValue : QI := ⟨((1264195315245 : Rat) / 1099511627776), ((1264195315247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6766b221262213b6 : q11EdgeS004G019082P01AtanSeries.lo = N3.frac (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f50afefd627121f : q11EdgeS004G019082P01AtanSeries.hi = N3.frac (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanSeries_exact : atser q11EdgeS004G019082P01AtanRatio = q11EdgeS004G019082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P01AtanRatio q11EdgeS004G019082P01AtanDown q11EdgeS004G019082P01AtanUp q11EdgeS004G019082P01AtanH0 q11EdgeS004G019082P01AtanP6 q11EdgeS004G019082P01AtanSeries
    q11EdgeS004G019082P01AtanDown_exact q11EdgeS004G019082P01AtanUp_exact q11EdgeS004G019082P01AtanH0_exact q11EdgeS004G019082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01AtanDown = N3.frac (-23450420663) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082P01AtanUp = N3.frac (-46900841325) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P01AtanH0 = N3.frac (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b022d77d731fe398
  have hBridge7 : q11EdgeS004G019082P01AtanP6 = N3.frac (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9fae7fb67970f160
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23450420663 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23450420662 rfl
  have hBridge11 : q11EdgeS004G019082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-23450420663 : Int) * (8732495086744929991954222887730852836461537389410000631036407048601831321678387279473831990841070831439444215544556062997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-204780683221749283693811732156551120538769796201367356176899198957811230485527452899089505485809874174634132665441883296866778507011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) = N3.frac (-204780683221749283693811732156551120538769796201367356176899198957811230485527452899089505485809874174634132665441883296866778507011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082P01AtanDown) = N3.frac (23450420663) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23450420663) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23450420663 : Int) * (27657164449830463854855512603621813804486462715324112725317628943498814729149450457362516091289785937913379763571957599706081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) = N3.frac (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat)) = N3.frac (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-204780683221749283693811732156551120538769796201367356176899198957811230485527452899089505485809874174634132665441883296866778507011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) - (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat))) = N3.frac (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-204780683221749283693811732156551120538769796201367356176899198957811230485527452899089505485809874174634132665441883296866778507011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (648572140694293336428778345639429911078267987363215659795929769014791464440455021420428747828851990479290755911833889183507364609151703 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-804585129741565227364002317150585875043675227953214264535563216022705852278881217238091263922848008310155544321857186571269112493008467617199516162402598897 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) + (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat))) = N3.frac (-804585129741565227364002317150585875043675227953214264535563216022705852278881217238091263922848008310155544321857186571269112493008467617199516162402598897) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46900841325 : Int) * 549755813888 - (-23450420663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G019082P01AtanUp - q11EdgeS004G019082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-804585129741565227364002317150585875043675227953214264535563216022705852278881217238091263922848008310155544321857186571269112493008467617199516162402598897 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) + (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P01AtanUp - q11EdgeS004G019082P01AtanDown)) = N3.frac (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082P01AtanSeries.lo = N3.frac (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6766b221262213b6
  have hBridge53 : q11EdgeS004G019082P01AtanSeries.hi = N3.frac (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f50afefd627121f
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) - (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat))) = q11EdgeS004G019082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082P01AtanDown * q11EdgeS004G019082P01AtanH0) + (((-q11EdgeS004G019082P01AtanDown) * q11EdgeS004G019082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P01AtanUp - q11EdgeS004G019082P01AtanDown)) = q11EdgeS004G019082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5468da0be7785680 : q11EdgeS004G019082P01AtanShifted.lo = N3.frac (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44b303d631989eab : q11EdgeS004G019082P01AtanShifted.hi = N3.frac (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanShifted_exact : atanS q11EdgeS004G019082P01AtanReduced = q11EdgeS004G019082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P01AtanReduced q11EdgeS004G019082P01AtanRatio q11EdgeS004G019082P01AtanIndex q11EdgeS004G019082P01AtanSeries q11EdgeS004G019082P01AtanShifted
    q11EdgeS004G019082P01AtanIndex_exact q11EdgeS004G019082P01AtanRatio_exact q11EdgeS004G019082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P01AtanSeries.lo = N3.frac (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6766b221262213b6
  have hBridge9 : q11EdgeS004G019082P01AtanSeries.hi = N3.frac (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f50afefd627121f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-804585129741565231858607252162038696495109163234463548307960368449790374664674516510596112495201306753726766775801480592754050962017319658905552903823900687 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G019082P01AtanSeries.lo) = N3.frac (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-804585129724399802138296278324586845842499303118931353972044707051703566482210700883704503381060998005895901274873006381771583033984364337844835887546417137 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G019082P01AtanSeries.hi) = N3.frac (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P01AtanShifted.lo = N3.frac (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5468da0be7785680
  have hBridge21 : q11EdgeS004G019082P01AtanShifted.hi = N3.frac (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44b303d631989eab
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G019082P01AtanSeries.lo) = q11EdgeS004G019082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G019082P01AtanSeries.hi) = q11EdgeS004G019082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2598eb6b70f33423 : q11EdgeS004G019082P01AtanPositive.lo = N3.frac (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59093307680672c9 : q11EdgeS004G019082P01AtanPositive.hi = N3.frac (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P01AtanPositive_exact : atanP q11EdgeS004G019082P01AtanMagnitude = q11EdgeS004G019082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P01AtanMagnitude q11EdgeS004G019082P01AtanReduced q11EdgeS004G019082P01AtanShifted q11EdgeS004G019082P01AtanPositive
    q11EdgeS004G019082P01AtanReduced_exact q11EdgeS004G019082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01AtanMagnitude = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt7 : (1 : Int) * 87528896395000000000 < (195467150881548190487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107938254486548190486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P01AtanShifted.lo = N3.frac (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5468da0be7785680
  have hBridge24 : q11EdgeS004G019082P01AtanShifted.hi = N3.frac (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44b303d631989eab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (151559968145195176592705872589936167193335368866942362958001978784119217492939065137198271066991526256570579903994910167680863480477824868238046845361757657321661383492243 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P01AtanShifted.hi) = N3.frac (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (757799840724338860016295728146973630232323100901530729925984750541243511263916841564153207836626701993092822151385389979857415286003828847484215635368636336358524403725089 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P01AtanShifted.lo) = N3.frac (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P01AtanPositive.lo = N3.frac (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2598eb6b70f33423
  have hBridge46 : q11EdgeS004G019082P01AtanPositive.hi = N3.frac (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59093307680672c9
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P01AtanShifted.hi) = q11EdgeS004G019082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P01AtanShifted.lo) = q11EdgeS004G019082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P01AtanValue_exact : atanI q11EdgeS004G019082P01AtanArgument = q11EdgeS004G019082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P01AtanArgument q11EdgeS004G019082P01AtanMagnitude q11EdgeS004G019082P01AtanPositive q11EdgeS004G019082P01AtanValue
    q11EdgeS004G019082P01AtanMagnitude_exact q11EdgeS004G019082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01AtanArgument = N3.frac (195467150881548190487) (87528896395000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt7 : (0 : Int) * 87528896395000000000 ≤ (195467150881548190487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195467150881548190487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P01AtanPositive.lo = N3.frac (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2598eb6b70f33423
  have hBridge10 : q11EdgeS004G019082P01AtanPositive.hi = N3.frac (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59093307680672c9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1264195315245 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266467582676875718791651797091465008896722915667937361168190579287587821613081673317748204930244467322425642500990125913207575543178237130690840535494073553964986875772928 rfl
  have hInt13 : (413903239336750549236712306801308912321543361941942562771680206925661474747898377553441522578025254785584616043218300145068873225082040742286947587709896252431388414655853 : Int) * 1099511627776 < ((1264195315245 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93517475752522988568563363781579922283937828873102320087363277343003845523267363119548917405742722030264032026661103087305586861874027347061072367981126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P01AtanPositive.lo) = N3.frac (1264195315245) 1099511627776 := root129_rdn_cert (1264195315245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1264195315247 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1332338396552097754477573637159417362024199603353224239025490290139565056192104015781195059253686994320893881763978507684543883175121045929486368121210416577758799956279295 rfl
  have hInt17 : (2069516196685389769139794795269986735026075932164720022001942696621185941971659218304810552066865929128615585643080341317708510104986779930153585590115939824350522409602271 : Int) * 1099511627776 ≤ (1264195315247 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 467586895594895782323502167205807293879104119351974167252278993013393279489641166405290552426248952442554490874277637318021928850140276459273196396165583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G019082P01AtanPositive.hi) = N3.frac (1264195315247) 1099511627776 := root129_rup_cert (1264195315247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P01AtanValue.lo = N3.frac (1264195315245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082P01AtanValue.hi = N3.frac (1264195315247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264195315245 : Int) * 1099511627776 = (1264195315245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P01AtanPositive.lo) = q11EdgeS004G019082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1264195315247 : Int) * 1099511627776 = (1264195315247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P01AtanPositive.hi) = q11EdgeS004G019082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P01 : EV := ⟨⟨((262724650115 : Rat) / 1099511627776), ((262724650119 : Rat) / 1099511627776)⟩, ⟨((10741534327 : Rat) / 17179869184), ((687458196929 : Rat) / 1099511627776)⟩, ⟨((1264195315245 : Rat) / 1099511627776), ((1264195315247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082P01AtU_exact : edge q11EdgeS004G019082P01U q11EdgeS004G019082Y = q11EdgeS004G019082P01 := by
  refine q11Edge082_exact q11EdgeS004G019082P01U q11EdgeS004G019082Y q11EdgeS004G019082P01LogArgument q11EdgeS004G019082P01AtanArgument q11EdgeS004G019082P01LogValue q11EdgeS004G019082P01AtanValue q11EdgeS004G019082P01
    q11EdgeS004G019082P01LogArgument_exact q11EdgeS004G019082P01AtanArgument_exact q11EdgeS004G019082P01LogValue_exact q11EdgeS004G019082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P01U = N3.frac (195467150881548190487) (114609385221728502500) := rfl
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
  have hInt17 : 0 < (114609385221728502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114609385221728502499 rfl
  have hInt18 : (0 : Int) * 114609385221728502500 ≤ (195467150881548190487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195467150881548190487 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P01LogValue.lo = N3.frac (10741534327) (8589934592) := rfl
  have hBridge25 : q11EdgeS004G019082P01LogValue.hi = N3.frac (687458196929) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (10741534327 : Int) * (17179869184 : Int) = (10741534327 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) = N3.frac (10741534327) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (687458196929 : Int) * (1099511627776 : Int) = (687458196929 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) = N3.frac (687458196929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P01AtanValue.lo = N3.frac (1264195315245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082P01AtanValue.hi = N3.frac (1264195315247) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((10741534327 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-6438334857 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) - (1 : Rat)) = N3.frac (-6438334857) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1968974245367958507314216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195467150881548190487 : Int) * (-6438334857 : Int) * (1968974245367958507314216960000 : Int) = (-1258482970919149992937727905359 : Int) * 114609385221728502500 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1258482970919149992937727905359) (1968974245367958507314216960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1264195315245 : Int) * (393794849073591701462843392 : Int) = (345792564909762403255546875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.lo) = N3.frac (345792564909762403255546875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1968974245367958507314216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1968974245367958507314216960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1258482970919149992937727905359 : Int) * 393794849073591701462843392 + (345792564909762403255546875 : Int) * 1968974245367958507314216960000) * (1968974245367958507314216960000 : Int) = (470479853629662023340006469641 : Int) * 1968974245367958507314216960000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.lo)) = N3.frac (470479853629662023340006469641) (1968974245367958507314216960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((687458196929 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-412053430847 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) - (1 : Rat)) = N3.frac (-412053430847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (195467150881548190487 : Int) * (-412053430847 : Int) * (126014351703549344468109885440000 : Int) = (-80542910138630132397133037752489 : Int) * 114609385221728502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) - (1 : Rat))) = N3.frac (-80542910138630132397133037752489) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1264195315247 : Int) * (393794849073591701462843392 : Int) = (345792564910309458858015625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.hi) = N3.frac (345792564910309458858015625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-80542910138630132397133037752489 : Int) * 393794849073591701462843392 + (345792564910309458858015625 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (30110710632668894437431962247511 : Int) * 126014351703549344468109885440000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.hi)) = N3.frac (30110710632668894437431962247511) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1968974245367958507314216960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (262724650115 : Int) * 1968974245367958507314216960000 ≤ (470479853629662023340006469641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420854893334898556148085948416 rfl
  have hInt80 : (470479853629662023340006469641 : Int) * 1099511627776 < ((262724650115 : Int)+1) * 1968974245367958507314216960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1548119352033059951166131011583 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.lo))) = N3.frac (262724650115) 1099511627776 := root129_rdn_cert (262724650115 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((262724650119 : Int)-1) * 126014351703549344468109885440000 < (30110710632668894437431962247511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56288142010700135009536532545535 rfl
  have hInt84 : (30110710632668894437431962247511 : Int) * 1099511627776 ≤ (262724650119 : Int) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69726209692849209458573352894464 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.hi))) = N3.frac (262724650119) 1099511627776 := root129_rup_cert (262724650119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P01.g.lo = N3.frac (262724650115) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (262724650115 : Int) * 1099511627776 = (262724650115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.lo))) = q11EdgeS004G019082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P01.g.hi = N3.frac (262724650119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (262724650119 : Int) * 1099511627776 = (262724650119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P01AtanValue.hi))) = q11EdgeS004G019082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P01.l.lo = N3.frac (10741534327) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10741534327 : Int) * 17179869184 = (10741534327 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.lo) = q11EdgeS004G019082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P01.l.hi = N3.frac (687458196929) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (687458196929 : Int) * 1099511627776 = (687458196929 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P01LogValue.hi) = q11EdgeS004G019082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P01.a.lo = N3.frac (1264195315245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1264195315245 : Int) * 1099511627776 = (1264195315245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082P01AtanValue.lo = q11EdgeS004G019082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P01.a.hi = N3.frac (1264195315247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1264195315247 : Int) * 1099511627776 = (1264195315247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082P01AtanValue.hi = q11EdgeS004G019082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P01_exact : edge (q11EdgeS004G019082X - pinnedEdge 1) q11EdgeS004G019082Y = q11EdgeS004G019082P01 := by
  rw [q11EdgeS004G019082P01U_exact]
  exact q11EdgeS004G019082P01AtU_exact

end Li2Lean.P0.Q11Data
end
