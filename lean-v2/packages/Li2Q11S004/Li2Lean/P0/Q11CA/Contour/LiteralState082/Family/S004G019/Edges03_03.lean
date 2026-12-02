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
def q11EdgeS004G019082P03U : Rat := ((83407402288058032431 : Rat) / 57304692610864251250)
def q11EdgeS004G019082P03LogArgument : Rat := ((8872121682473609302586588572019047769761 : Rat) / 3283827795225639916538863455223126562500)
def q11EdgeS004G019082P03AtanArgument : Rat := ((83407402288058032431 : Rat) / 43764448197500000000)
theorem q11EdgeS004G019082P03U_exact : q11EdgeS004G019082X - pinnedEdge 3 = q11EdgeS004G019082P03U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (20 : Int) * 229218770443457005000) * (57304692610864251250 : Int) = (83407402288058032431 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 3) = N3.frac (83407402288058032431) (57304692610864251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P03U = N3.frac (83407402288058032431) (57304692610864251250) := rfl
  have hInt9 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (83407402288058032431 : Int) * 57304692610864251250 = (83407402288058032431 : Int) * 57304692610864251250 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 3) = q11EdgeS004G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P03LogArgument_exact : q11EdgeS004G019082P03U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P03LogArgument := by
  have hBridge1 : q11EdgeS004G019082P03U = N3.frac (83407402288058032431) (57304692610864251250) := rfl
  have hInt2 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83407402288058032431 : Int) * (83407402288058032431 : Int) * (3283827795225639916538863455223126562500 : Int) = (6956794756441948303580338572019047769761 : Int) * 57304692610864251250 * 57304692610864251250 := rfl
  have hBridge6 : (q11EdgeS004G019082P03U * q11EdgeS004G019082P03U) = N3.frac (6956794756441948303580338572019047769761) (3283827795225639916538863455223126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03U ^ 2) = (q11EdgeS004G019082P03U * q11EdgeS004G019082P03U) := pow_two q11EdgeS004G019082P03U
  have hBridge8 : (q11EdgeS004G019082P03U ^ 2) = N3.frac (6956794756441948303580338572019047769761) (3283827795225639916538863455223126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6956794756441948303580338572019047769761 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 3283827795225639916538863455223126562500) * (3283827795225639916538863455223126562500 : Int) = (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P03U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P03LogArgument = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := rfl
  have hInt23 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 = (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 := rfl
  have hBridge26 : ((q11EdgeS004G019082P03U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P03AtanArgument_exact : q11EdgeS004G019082P03U / q11EdgeS004G019082Y = q11EdgeS004G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P03U = N3.frac (83407402288058032431) (57304692610864251250) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83407402288058032431 : Int) * 45843754088691401 * (43764448197500000000 : Int) = (83407402288058032431 : Int) * 57304692610864251250 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P03U / q11EdgeS004G019082Y) = N3.frac (83407402288058032431) (43764448197500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P03AtanArgument = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hInt10 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83407402288058032431 : Int) * 43764448197500000000 = (83407402288058032431 : Int) * 43764448197500000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P03U / q11EdgeS004G019082Y) = q11EdgeS004G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P03LogK : Int := 2
def q11EdgeS004G019082P03LogDown : Rat := ((742654728051 : Rat) / 1099511627776)
def q11EdgeS004G019082P03LogUp : Rat := ((185663682013 : Rat) / 274877906944)
def q11EdgeS004G019082P03LogY : Rat := ((-356856899725 : Rat) / 1842166355827)
theorem q11EdgeS004G019082P03LogK_exact : logRed q11EdgeS004G019082P03LogArgument = q11EdgeS004G019082P03LogK := by
  have hBridge1 : q11EdgeS004G019082P03LogArgument = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := rfl
  have hInt2 : (3283827795225639916538863455223126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (149117886078071186395721436070036359341 : Int) * 8872121682473609302586588572019047769761 + (-402881062229080403509133123924848855459 : Int) * 3283827795225639916538863455223126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P03LogArgument.num = (8872121682473609302586588572019047769761 : Int) ∧ q11EdgeS004G019082P03LogArgument.den = (3283827795225639916538863455223126562500 : Nat) := N3.canonical hInt2 (149117886078071186395721436070036359341) (-402881062229080403509133123924848855459) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8872121682473609302586588572019047769761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8872121682473609302586588572019047769761 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8872121682473609302586588572019047769761 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 3283827795225639916538863455223126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (3283827795225639916538863455223126562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 3283827795225639916538863455223126562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6567655590451279833077726910446253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8872121682473609302586588572019047769761 : Int) * 1 * (6567655590451279833077726910446253125000 : Int) = (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P03LogArgument / pow2z (1 : Int)) = N3.frac (8872121682473609302586588572019047769761) (6567655590451279833077726910446253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6567655590451279833077726910446253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6567655590451279833077726910446253124999 rfl
  have hInt41 : (4 : Int) * 6567655590451279833077726910446253125000 < (8872121682473609302586588572019047769761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345742685615708575448858074272130809282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G019082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8872121682473609302586588572019047769761 : Int) - (Nat.log2 3283827795225639916538863455223126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G019082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G019082P03LogDown_exact : rdn (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK) = q11EdgeS004G019082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogArgument = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := rfl
  have hInt10 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8872121682473609302586588572019047769761 : Int) * 1 * (13135311180902559666155453820892506250000 : Int) = (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK) = N3.frac (8872121682473609302586588572019047769761) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13135311180902559666155453820892506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (742654728051 : Int) * 13135311180902559666155453820892506250000 ≤ (8872121682473609302586588572019047769761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4851860850356221962049529009851761731536 rfl
  have hInt18 : (8872121682473609302586588572019047769761 : Int) * 1099511627776 < ((742654728051 : Int)+1) * 13135311180902559666155453820892506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8283450330546337704105924811040744518463 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK)) = N3.frac (742654728051) 1099511627776 := root129_rdn_cert (742654728051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P03LogDown = N3.frac (742654728051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742654728051 : Int) * 1099511627776 = (742654728051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK)) = q11EdgeS004G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P03LogUp_exact : rup (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK) = q11EdgeS004G019082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogArgument = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := rfl
  have hInt10 : (3283827795225639916538863455223126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8872121682473609302586588572019047769761 : Int) * 1 * (13135311180902559666155453820892506250000 : Int) = (8872121682473609302586588572019047769761 : Int) * 3283827795225639916538863455223126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK) = N3.frac (8872121682473609302586588572019047769761) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13135311180902559666155453820892506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((742654728052 : Int)-1) * 13135311180902559666155453820892506250000 < (8872121682473609302586588572019047769761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4851860850356221962049529009851761731535 rfl
  have hInt18 : (8872121682473609302586588572019047769761 : Int) * 1099511627776 ≤ (742654728052 : Int) * 13135311180902559666155453820892506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8283450330546337704105924811040744518464 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK)) = N3.frac (742654728052) 1099511627776 := root129_rup_cert (742654728052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P03LogUp = N3.frac (185663682013) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742654728052 : Int) * 274877906944 = (185663682013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P03LogArgument / pow2z q11EdgeS004G019082P03LogK)) = q11EdgeS004G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P03LogY_exact : logCoordinate q11EdgeS004G019082P03LogDown = q11EdgeS004G019082P03LogY := by
  have hBridge1 : q11EdgeS004G019082P03LogDown = N3.frac (742654728051) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((742654728051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-356856899725 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P03LogDown - (1 : Rat)) = N3.frac (-356856899725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((742654728051 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1842166355827 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P03LogDown + (1 : Rat)) = N3.frac (1842166355827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-356856899725 : Int) * 1099511627776 * (1842166355827 : Int) = (-356856899725 : Int) * 1099511627776 * (1842166355827 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P03LogDown - (1 : Rat)) / (q11EdgeS004G019082P03LogDown + (1 : Rat))) = N3.frac (-356856899725) (1842166355827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P03LogDown = ((q11EdgeS004G019082P03LogDown - (1 : Rat)) / (q11EdgeS004G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P03LogDown = N3.frac (-356856899725) (1842166355827) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt23 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-356856899725 : Int) * 1842166355827 = (-356856899725 : Int) * 1842166355827 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P03LogDown = q11EdgeS004G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P03LogH0 : Rat := ((45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876 : Rat) / 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251)
def q11EdgeS004G019082P03LogH1 : Rat := ((4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473 : Rat) / 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419)
def q11EdgeS004G019082P03LogH2 : Rat := ((3975912479773186062599156555638313470143238542502778148467585040988318027936 : Rat) / 19345425084409538135302224786511872049215074589374507635115722643841068624055)
def q11EdgeS004G019082P03LogH3 : Rat := ((167774021120161457225007843683653502422901775304937 : Rat) / 1140120041713904930880382856226151894542026070967059)
def q11EdgeS004G019082P03LogH4 : Rat := ((38475467329882269291073844 : Rat) / 335964111371551988508538971)
def q11EdgeS004G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P03LogP1 : Rat := ((127346846881338705075625 : Rat) / 3393576882540929176853929)
def q11EdgeS004G019082P03LogP2 : Rat := ((16217219410619125474967983521879504136969140625 : Rat) / 11516364057716211423034170264910625197394202737041)
def q11EdgeS004G019082P03LogP3 : Rat := ((2065211757125187691797775164760190721566047153884881273758681884765625 : Rat) / 39081666837190986131923686437397721311545605231059611384072166957254684089)
def q11EdgeS004G019082P03LogP4 : Rat := ((262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625 : Rat) / 132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681)
def q11EdgeS004G019082P03LogP5 : Rat := ((33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625 : Rat) / 450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649)
def q11EdgeS004G019082P03LogP6 : Rat := ((4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625 : Rat) / 1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921)
theorem q11EdgeS004G019082P03LogH6_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 6 0 = q11EdgeS004G019082P03LogH6 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P03LogH5_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 5 1 = q11EdgeS004G019082P03LogH5 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3393576882540929176853929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH6)) = q11EdgeS004G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 5 0 q11EdgeS004G019082P03LogH6 q11EdgeS004G019082P03LogH5 q11EdgeS004G019082P03LogH6_exact hBridge32
theorem q11EdgeS004G019082P03LogH4_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 4 2 = q11EdgeS004G019082P03LogH4 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH4 = N3.frac (38475467329882269291073844) (335964111371551988508538971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37329345707950220945393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (1 : Int) * (37329345707950220945393219 : Int) = (127346846881338705075625 : Int) * 3393576882540929176853929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH5) = N3.frac (127346846881338705075625) (37329345707950220945393219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37329345707950220945393219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (335964111371551988508538971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37329345707950220945393219 + (127346846881338705075625 : Int) * 9) * (335964111371551988508538971 : Int) = (38475467329882269291073844 : Int) * 9 * 37329345707950220945393219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH5)) = N3.frac (38475467329882269291073844) (335964111371551988508538971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (335964111371551988508538971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (335964111371551988508538971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38475467329882269291073844 : Int) * 335964111371551988508538971 = (38475467329882269291073844 : Int) * 335964111371551988508538971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH5)) = q11EdgeS004G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 4 1 q11EdgeS004G019082P03LogH5 q11EdgeS004G019082P03LogH4 q11EdgeS004G019082P03LogH5_exact hBridge32
theorem q11EdgeS004G019082P03LogH3_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 3 3 = q11EdgeS004G019082P03LogH3 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH3 = N3.frac (167774021120161457225007843683653502422901775304937) (1140120041713904930880382856226151894542026070967059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH4 = N3.frac (38475467329882269291073844) (335964111371551988508538971) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335964111371551988508538971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (38475467329882269291073844 : Int) * (1140120041713904930880382856226151894542026070967059 : Int) = (4899729446746467099238864222774660345469479452500 : Int) * 3393576882540929176853929 * 335964111371551988508538971 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH4) = N3.frac (4899729446746467099238864222774660345469479452500) (1140120041713904930880382856226151894542026070967059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1140120041713904930880382856226151894542026070967059 + (4899729446746467099238864222774660345469479452500 : Int) * 7) * (1140120041713904930880382856226151894542026070967059 : Int) = (167774021120161457225007843683653502422901775304937 : Int) * 7 * 1140120041713904930880382856226151894542026070967059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH4)) = N3.frac (167774021120161457225007843683653502422901775304937) (1140120041713904930880382856226151894542026070967059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167774021120161457225007843683653502422901775304937 : Int) * 1140120041713904930880382856226151894542026070967059 = (167774021120161457225007843683653502422901775304937 : Int) * 1140120041713904930880382856226151894542026070967059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH4)) = q11EdgeS004G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 3 2 q11EdgeS004G019082P03LogH4 q11EdgeS004G019082P03LogH3 q11EdgeS004G019082P03LogH4_exact hBridge32
theorem q11EdgeS004G019082P03LogH2_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 2 4 = q11EdgeS004G019082P03LogH2 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH2 = N3.frac (3975912479773186062599156555638313470143238542502778148467585040988318027936) (19345425084409538135302224786511872049215074589374507635115722643841068624055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH3 = N3.frac (167774021120161457225007843683653502422901775304937) (1140120041713904930880382856226151894542026070967059) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1140120041713904930880382856226151894542026070967059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3869085016881907627060444957302374409843014917874901527023144528768213724811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (167774021120161457225007843683653502422901775304937 : Int) * (3869085016881907627060444957302374409843014917874901527023144528768213724811 : Int) = (21365492578255687107742319667187812060044724925575324288888102444020860625 : Int) * 3393576882540929176853929 * 1140120041713904930880382856226151894542026070967059 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH3) = N3.frac (21365492578255687107742319667187812060044724925575324288888102444020860625) (3869085016881907627060444957302374409843014917874901527023144528768213724811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3869085016881907627060444957302374409843014917874901527023144528768213724811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19345425084409538135302224786511872049215074589374507635115722643841068624055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3869085016881907627060444957302374409843014917874901527023144528768213724811 + (21365492578255687107742319667187812060044724925575324288888102444020860625 : Int) * 5) * (19345425084409538135302224786511872049215074589374507635115722643841068624055 : Int) = (3975912479773186062599156555638313470143238542502778148467585040988318027936 : Int) * 5 * 3869085016881907627060444957302374409843014917874901527023144528768213724811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH3)) = N3.frac (3975912479773186062599156555638313470143238542502778148467585040988318027936) (19345425084409538135302224786511872049215074589374507635115722643841068624055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19345425084409538135302224786511872049215074589374507635115722643841068624055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19345425084409538135302224786511872049215074589374507635115722643841068624055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3975912479773186062599156555638313470143238542502778148467585040988318027936 : Int) * 19345425084409538135302224786511872049215074589374507635115722643841068624055 = (3975912479773186062599156555638313470143238542502778148467585040988318027936 : Int) * 19345425084409538135302224786511872049215074589374507635115722643841068624055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH3)) = q11EdgeS004G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 2 3 q11EdgeS004G019082P03LogH3 q11EdgeS004G019082P03LogH2 q11EdgeS004G019082P03LogH3_exact hBridge32
theorem q11EdgeS004G019082P03LogH1_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 1 5 = q11EdgeS004G019082P03LogH1 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH1 = N3.frac (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473) (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH2 = N3.frac (3975912479773186062599156555638313470143238542502778148467585040988318027936) (19345425084409538135302224786511872049215074589374507635115722643841068624055) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19345425084409538135302224786511872049215074589374507635115722643841068624055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (3975912479773186062599156555638313470143238542502778148467585040988318027936 : Int) * (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) = (101263983555055919372095605807759901200929890658722244236027011051226951136493347890001922748532000 : Int) * 3393576882540929176853929 * 19345425084409538135302224786511872049215074589374507635115722643841068624055 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH2) = N3.frac (101263983555055919372095605807759901200929890658722244236027011051226951136493347890001922748532000) (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 + (101263983555055919372095605807759901200929890658722244236027011051226951136493347890001922748532000 : Int) * 3) * (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) = (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473 : Int) * 3 * 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH2)) = N3.frac (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473) (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473 : Int) * 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 = (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473 : Int) * 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH2)) = q11EdgeS004G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 1 4 q11EdgeS004G019082P03LogH2 q11EdgeS004G019082P03LogH1 q11EdgeS004G019082P03LogH2_exact hBridge32
theorem q11EdgeS004G019082P03LogH0_exact : hsum (q11EdgeS004G019082P03LogY ^ 2) 0 6 = q11EdgeS004G019082P03LogH0 := by
  have hBridge1 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt2 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge6 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge8 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P03LogH0 = N3.frac (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876) (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P03LogH1 = N3.frac (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473) (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419) := rfl
  have hInt19 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127346846881338705075625 : Int) * (4477943140180363392909296907517655625189821873587229583048312208275347658436014797477474243931909473 : Int) * (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) = (570251939415889757789697114362153033702962918874930089182120529798684295150425576729687874649821346021109350808403118895625 : Int) * 3393576882540929176853929 * 13130037469875922420611603905129687171966675948785522016436855591672362121898564348762416963550132419 := rfl
  have hBridge23 : ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH1) = N3.frac (570251939415889757789697114362153033702962918874930089182120529798684295150425576729687874649821346021109350808403118895625) (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 + (570251939415889757789697114362153033702962918874930089182120529798684295150425576729687874649821346021109350808403118895625 : Int) * 1) * (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) = (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876 : Int) * 1 * 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH1)) = N3.frac (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876) (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876 : Int) * 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 = (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876 : Int) * 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P03LogY ^ 2) * q11EdgeS004G019082P03LogH1)) = q11EdgeS004G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 0 5 q11EdgeS004G019082P03LogH1 q11EdgeS004G019082P03LogH0 q11EdgeS004G019082P03LogH1_exact hBridge32
theorem q11EdgeS004G019082P03LogP0_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P03LogP0 := by
  have hBridge1 : q11EdgeS004G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P03LogP1_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P03LogP1 := by
  have hBridge1 : q11EdgeS004G019082P03LogP1 = N3.frac (127346846881338705075625) (3393576882540929176853929) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (127346846881338705075625 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP0 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127346846881338705075625 : Int) * 3393576882540929176853929 = (127346846881338705075625 : Int) * 3393576882540929176853929 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP0 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 0 q11EdgeS004G019082P03LogP0 q11EdgeS004G019082P03LogP1 q11EdgeS004G019082P03LogP0_exact hBridge19
theorem q11EdgeS004G019082P03LogP2_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P03LogP2 := by
  have hBridge1 : q11EdgeS004G019082P03LogP2 = N3.frac (16217219410619125474967983521879504136969140625) (11516364057716211423034170264910625197394202737041) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP1 = N3.frac (127346846881338705075625) (3393576882540929176853929) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11516364057716211423034170264910625197394202737041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127346846881338705075625 : Int) * (127346846881338705075625 : Int) * (11516364057716211423034170264910625197394202737041 : Int) = (16217219410619125474967983521879504136969140625 : Int) * 3393576882540929176853929 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP1 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (16217219410619125474967983521879504136969140625) (11516364057716211423034170264910625197394202737041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11516364057716211423034170264910625197394202737041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11516364057716211423034170264910625197394202737041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16217219410619125474967983521879504136969140625 : Int) * 11516364057716211423034170264910625197394202737041 = (16217219410619125474967983521879504136969140625 : Int) * 11516364057716211423034170264910625197394202737041 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP1 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 1 q11EdgeS004G019082P03LogP1 q11EdgeS004G019082P03LogP2 q11EdgeS004G019082P03LogP1_exact hBridge19
theorem q11EdgeS004G019082P03LogP3_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P03LogP3 := by
  have hBridge1 : q11EdgeS004G019082P03LogP3 = N3.frac (2065211757125187691797775164760190721566047153884881273758681884765625) (39081666837190986131923686437397721311545605231059611384072166957254684089) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP2 = N3.frac (16217219410619125474967983521879504136969140625) (11516364057716211423034170264910625197394202737041) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (11516364057716211423034170264910625197394202737041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39081666837190986131923686437397721311545605231059611384072166957254684089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16217219410619125474967983521879504136969140625 : Int) * (127346846881338705075625 : Int) * (39081666837190986131923686437397721311545605231059611384072166957254684089 : Int) = (2065211757125187691797775164760190721566047153884881273758681884765625 : Int) * 11516364057716211423034170264910625197394202737041 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP2 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (2065211757125187691797775164760190721566047153884881273758681884765625) (39081666837190986131923686437397721311545605231059611384072166957254684089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39081666837190986131923686437397721311545605231059611384072166957254684089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39081666837190986131923686437397721311545605231059611384072166957254684089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2065211757125187691797775164760190721566047153884881273758681884765625 : Int) * 39081666837190986131923686437397721311545605231059611384072166957254684089 = (2065211757125187691797775164760190721566047153884881273758681884765625 : Int) * 39081666837190986131923686437397721311545605231059611384072166957254684089 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP2 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 2 q11EdgeS004G019082P03LogP2 q11EdgeS004G019082P03LogP3 q11EdgeS004G019082P03LogP2_exact hBridge19
theorem q11EdgeS004G019082P03LogP4_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P03LogP4 := by
  have hBridge1 : q11EdgeS004G019082P03LogP4 = N3.frac (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625) (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP3 = N3.frac (2065211757125187691797775164760190721566047153884881273758681884765625) (39081666837190986131923686437397721311545605231059611384072166957254684089) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (39081666837190986131923686437397721311545605231059611384072166957254684089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2065211757125187691797775164760190721566047153884881273758681884765625 : Int) * (127346846881338705075625 : Int) * (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 : Int) = (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625 : Int) * 39081666837190986131923686437397721311545605231059611384072166957254684089 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP3 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625) (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625 : Int) * 132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 = (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625 : Int) * 132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP3 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 3 q11EdgeS004G019082P03LogP3 q11EdgeS004G019082P03LogP4 q11EdgeS004G019082P03LogP3_exact hBridge19
theorem q11EdgeS004G019082P03LogP5_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P03LogP5 := by
  have hBridge1 : q11EdgeS004G019082P03LogP5 = N3.frac (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625) (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP4 = N3.frac (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625) (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262998205412161735440135819352923239533015158667541271189900000048009114123045483551025390625 : Int) * (127346846881338705075625 : Int) * (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 : Int) = (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625 : Int) * 132626641109857802228400039445754415878451272209954767842796521128003657796955195442044615793435681 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP4 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625) (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625 : Int) * 450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 = (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625 : Int) * 450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP4 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 4 q11EdgeS004G019082P03LogP4 q11EdgeS004G019082P03LogP5 q11EdgeS004G019082P03LogP4_exact hBridge19
theorem q11EdgeS004G019082P03LogP6_exact : (q11EdgeS004G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P03LogP6 := by
  have hBridge1 : q11EdgeS004G019082P03LogP6 = N3.frac (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625) (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921) := rfl
  have hBridge2 : q11EdgeS004G019082P03LogP5 = N3.frac (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625) (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649) := rfl
  have hBridge3 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hInt4 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge8 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge10 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge9.trans hBridge8
  have hInt11 : (450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33491992194689424845355572853877174729911570559498148135969052920306893018372376217800769946526552639102935791015625 : Int) * (127346846881338705075625 : Int) * (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 : Int) = (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625 : Int) * 450078703279465879754083299163879439109380809498557135846343832323467460569855200869322363647455717260536107852201593640649 * 3393576882540929176853929 := rfl
  have hBridge15 : (q11EdgeS004G019082P03LogP5 * (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625) (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625 : Int) * 1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 = (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625 : Int) * 1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 := rfl
  have hBridge19 : (q11EdgeS004G019082P03LogP5 * (q11EdgeS004G019082P03LogY ^ 2)) = q11EdgeS004G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03LogY ^ 2) 5 q11EdgeS004G019082P03LogP5 q11EdgeS004G019082P03LogP6 q11EdgeS004G019082P03LogP5_exact hBridge19
def q11EdgeS004G019082P03LogPositive : QI := ⟨((1092809237489 : Rat) / 1099511627776), ((1092809239963 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082P03LogPositive_exact : logPos q11EdgeS004G019082P03LogArgument q11EdgeS004G019082P03LogK = q11EdgeS004G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P03LogArgument q11EdgeS004G019082P03LogK q11EdgeS004G019082P03LogDown q11EdgeS004G019082P03LogUp q11EdgeS004G019082P03LogY q11EdgeS004G019082P03LogH0 q11EdgeS004G019082P03LogP6 q11EdgeS004G019082P03LogPositive
    q11EdgeS004G019082P03LogDown_exact q11EdgeS004G019082P03LogUp_exact q11EdgeS004G019082P03LogY_exact q11EdgeS004G019082P03LogH0_exact q11EdgeS004G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03LogDown = N3.frac (742654728051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P03LogUp = N3.frac (185663682013) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G019082P03LogY = N3.frac (-356856899725) (1842166355827) := rfl
  have hBridge7 : q11EdgeS004G019082P03LogH0 = N3.frac (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876) (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251) := rfl
  have hBridge8 : q11EdgeS004G019082P03LogP6 = N3.frac (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625) (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (742654728051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742654728050 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1842166355827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842166355826 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-356856899725 : Int) * 1 < (0 : Int) * 1842166355827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356856899724 rfl
  have hBridge16 : q11EdgeS004G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P03LogY) = N3.frac (356856899725) (1842166355827) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-356856899725) (1842166355827))
  have hInt18 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-356856899725 : Int) * (45128043564083011853443943731586217505531663059232086537970159929821962891566090462792601875747937354814184028176360889319876 : Int) * (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) = (-16104253716933402972560431824131205135563552317140871441182939767118689248698271392491058371045628590002507015750628192495434813181434100 : Int) * 1842166355827 * 44557791624667122095654246617224064471828700140357156448788039400023278596415664886062914001098116008793074677367957770424251 := rfl
  have hBridge22 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0) = N3.frac (-16104253716933402972560431824131205135563552317140871441182939767118689248698271392491058371045628590002507015750628192495434813181434100) (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16104253716933402972560431824131205135563552317140871441182939767118689248698271392491058371045628590002507015750628192495434813181434100 : Int) * (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) = (-32208507433866805945120863648262410271127104634281742882365879534237378497396542784982116742091257180005014031501256384990869626362868200 : Int) * 1 * 82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) = N3.frac (-32208507433866805945120863648262410271127104634281742882365879534237378497396542784982116742091257180005014031501256384990869626362868200) (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2813681937679426041764878450337148709609044926567410698723782196905338182674578720040310186728167980151031086253824725691991721158497423675856250986887589409667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356856899725 : Int) * (4265099601768105234880587431588370670744418972251994208330223894623348651591547087346397157145484617988549520593739315552771091461181640625 : Int) * (2813681937679426041764878450337148709609044926567410698723782196905338182674578720040310186728167980151031086253824725691991721158497423675856250986887589409667 : Int) = (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 1842166355827 * 1527376682773193697325694162213053574881324775981241449275787863552779748556655117058609185662115831883413858834828988305775537752463758331189759921 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) = N3.frac (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125) (2813681937679426041764878450337148709609044926567410698723782196905338182674578720040310186728167980151031086253824725691991721158497423675856250986887589409667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1842166355827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-356856899725 : Int) * (-356856899725 : Int) * (3393576882540929176853929 : Int) = (127346846881338705075625 : Int) * 1842166355827 * 1842166355827 := rfl
  have hBridge37 : (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) = N3.frac (127346846881338705075625) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P03LogY ^ 2) = (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogY) := pow_two q11EdgeS004G019082P03LogY
  have hBridge39 : (q11EdgeS004G019082P03LogY ^ 2) = N3.frac (127346846881338705075625) (3393576882540929176853929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3393576882540929176853929 - (127346846881338705075625 : Int) * 1) * (3393576882540929176853929 : Int) = (3266230035659590471778304 : Int) * 1 * 3393576882540929176853929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2)) = N3.frac (3266230035659590471778304) (3393576882540929176853929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2813681937679426041764878450337148709609044926567410698723782196905338182674578720040310186728167980151031086253824725691991721158497423675856250986887589409667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3393576882540929176853929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2708096139775780426875108592199381825020928282906646048198824133611965318263780824144653235855430079927369795008409482039429651464027482377033706663042237857792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3266230035659590471778304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 3393576882540929176853929 * (2708096139775780426875108592199381825020928282906646048198824133611965318263780824144653235855430079927369795008409482039429651464027482377033706663042237857792 : Int) = (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 2813681937679426041764878450337148709609044926567410698723782196905338182674578720040310186728167980151031086253824725691991721158497423675856250986887589409667 * (3266230035659590471778304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))) = N3.frac (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125) (2708096139775780426875108592199381825020928282906646048198824133611965318263780824144653235855430079927369795008409482039429651464027482377033706663042237857792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2708096139775780426875108592199381825020928282906646048198824133611965318263780824144653235855430079927369795008409482039429651464027482377033706663042237857792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * (1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 : Int) = (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 1 * 2708096139775780426875108592199381825020928282906646048198824133611965318263780824144653235855430079927369795008409482039429651464027482377033706663042237857792 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2)))) = N3.frac (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125) (1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G019082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((185663682013 : Int) * 1099511627776 - (742654728051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (742654728051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (742654728051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (742654728051 : Int) = (1 : Int) * 1099511627776 * (742654728051 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) / q11EdgeS004G019082P03LogDown) = N3.frac (1) (742654728051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32208507433866805945120863648262410271127104634281742882365879534237378497396542784982116742091257180005014031501256384990869626362868200 : Int) * 1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 - (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577) * (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) = (-17533399114270491020049763463983719115146969607941064849512875198514616138412232775253930327399128842110121547660313759887463920508688222371342622902319502416925 : Int) * 82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 * 1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) = N3.frac (-17533399114270491020049763463983719115146969607941064849512875198514616138412232775253930327399128842110121547660313759887463920508688222371342622902319502416925) (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17533399114270491020049763463983719115146969607941064849512875198514616138412232775253930327399128842110121547660313759887463920508688222371342622902319502416925 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) * (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Int) = (21176912601837007170404805775267837747706544248577074502946572789301787805469218105341335107738675263114066220154282958063960924632314490507061768435393332518652003602308244031 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogK : Rat) * L2.lo)) = N3.frac (21176912601837007170404805775267837747706544248577074502946572789301787805469218105341335107738675263114066220154282958063960924632314490507061768435393332518652003602308244031) (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32208507433866805945120863648262410271127104634281742882365879534237378497396542784982116742091257180005014031501256384990869626362868200 : Int) * 1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 + (1522030220905298162507029361423426489925972112284317454633379468050403296404718680606789066647491271558069747468716853393005366331441700458526611328125 : Int) * 82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577) * (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) = (-17533399013816496440300084738519781261200821272826905438747923192711571247085615212542497407351050443375697624827710426952151596570334044496190392639563154760675 : Int) * 82082864620911854072891054804228797018797978040152066309503975092284978630927812847295763446855412244193628266921604517919670344415960577 * 1354048069887890213437554296099690912510464141453323024099412066805982659131890412072326617927715039963684897504204741019714825732013741188516853331521118928896 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) = N3.frac (-17533399013816496440300084738519781261200821272826905438747923192711571247085615212542497407351050443375697624827710426952151596570334044496190392639563154760675) (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742654728051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17533399013816496440300084738519781261200821272826905438747923192711571247085615212542497407351050443375697624827710426952151596570334044496190392639563154760675 : Int) * 742654728051 + (1 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) * (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) = (-17533399013756329064238847515959048848519416453081256864810706458901882843970374668093320863723796009917590534970957855338624650436947662828458321062195211969507 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 * 742654728051 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) / q11EdgeS004G019082P03LogDown)) = N3.frac (-17533399013756329064238847515959048848519416453081256864810706458901882843970374668093320863723796009917590534970957855338624650436947662828458321062195211969507) (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17533399013756329064238847515959048848519416453081256864810706458901882843970374668093320863723796009917590534970957855338624650436947662828458321062195211969507 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568) * (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Int) = (21176912649765894516624957257200130218979218684384487406221041865910756833003902908145235024949272110357043634033956485393616797600519977019334355419282529565818881501421133249 : Int) * 44683586306300377043439291771289800112845316667959659795280598204597427751352383598386778391614596318801601617638756453650589249156453459221056159940196924653568 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) / q11EdgeS004G019082P03LogDown)) + ((q11EdgeS004G019082P03LogK : Rat) * L2.hi)) = N3.frac (21176912649765894516624957257200130218979218684384487406221041865910756833003902908145235024949272110357043634033956485393616797600519977019334355419282529565818881501421133249) (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1092809237489 : Int) * 21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 ≤ (21176912601837007170404805775267837747706544248577074502946572789301787805469218105341335107738675263114066220154282958063960924632314490507061768435393332518652003602308244031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6296469198156809022383935758176938922432803507027544542478919734022465237609025738839877981998369923369657929428596563974094843139618026617082637427192186057753145429045805056 rfl
  have hInt115 : (21176912601837007170404805775267837747706544248577074502946572789301787805469218105341335107738675263114066220154282958063960924632314490507061768435393332518652003602308244031 : Int) * 1099511627776 < ((1092809237489 : Int)+1) * 21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15010325114463533729805362762526281498807677234454074241128848422314046255765028024734139729457259577401674629031046062621683264101275079472059284541361797942246854570954194943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogK : Rat) * L2.lo))) = N3.frac (1092809237489) 1099511627776 := root129_rdn_cert (1092809237489 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1092809239963 : Int)-1) * 21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 < (21176912649765894516624957257200130218979218684384487406221041865910756833003902908145235024949272110357043634033956485393616797600519977019334355419282529565818881501421133249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12963077623096819610922242967440824458234911949641827604971450819658593953579635313509054460846328635506936292417932437804726805173811783847670941745256322023205075894585524223 rfl
  have hInt119 : (21176912649765894516624957257200130218979218684384487406221041865910756833003902908145235024949272110357043634033956485393616797600519977019334355419282529565818881501421133249 : Int) * 1099511627776 ≤ (1092809239963 : Int) * 21306794312620342752189298520703220421240480741481618783607768156336511493374053763574017711455629500771332558459642626595778107240893106089141921968553984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8343716689523523141267055553262395963005568791839791178636317336677917539794418450064963250609300865264396266041710188791051302067081322241470980223297661976794924105414475776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) / q11EdgeS004G019082P03LogDown)) + ((q11EdgeS004G019082P03LogK : Rat) * L2.hi))) = N3.frac (1092809239963) 1099511627776 := root129_rup_cert (1092809239963 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P03LogPositive.lo = N3.frac (1092809237489) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G019082P03LogPositive.hi = N3.frac (1092809239963) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1092809237489 : Int) * 1099511627776 = (1092809237489 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogK : Rat) * L2.lo))) = q11EdgeS004G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1092809239963 : Int) * 1099511627776 = (1092809239963 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P03LogY * q11EdgeS004G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P03LogY) * q11EdgeS004G019082P03LogP6) / ((1 : Rat) - (q11EdgeS004G019082P03LogY ^ 2))))) + ((q11EdgeS004G019082P03LogUp - q11EdgeS004G019082P03LogDown) / q11EdgeS004G019082P03LogDown)) + ((q11EdgeS004G019082P03LogK : Rat) * L2.hi))) = q11EdgeS004G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P03LogValue : QI := ⟨((1092809237489 : Rat) / 1099511627776), ((1092809239963 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082P03LogValue_exact : logI q11EdgeS004G019082P03LogArgument = q11EdgeS004G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P03LogArgument q11EdgeS004G019082P03LogK q11EdgeS004G019082P03LogPositive q11EdgeS004G019082P03LogValue q11EdgeS004G019082P03LogK_exact q11EdgeS004G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03LogArgument = N3.frac (8872121682473609302586588572019047769761) (3283827795225639916538863455223126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3283827795225639916538863455223126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3283827795225639916538863455223126562499 rfl
  have hInt7 : (0 : Int) * 3283827795225639916538863455223126562500 < (8872121682473609302586588572019047769761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8872121682473609302586588572019047769760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P03LogPositive.lo = N3.frac (1092809237489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082P03LogPositive.hi = N3.frac (1092809239963) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082P03LogValue.lo = N3.frac (1092809237489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082P03LogValue.hi = N3.frac (1092809239963) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1092809237489 : Int) * 1099511627776 = (1092809237489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082P03LogPositive.lo = q11EdgeS004G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1092809239963 : Int) * 1099511627776 = (1092809239963 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082P03LogPositive.hi = q11EdgeS004G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P03AtanMagnitude : Rat := ((83407402288058032431 : Rat) / 43764448197500000000)
def q11EdgeS004G019082P03AtanReduced : Rat := ((43764448197500000000 : Rat) / 83407402288058032431)
def q11EdgeS004G019082P03AtanRatio : Rat := ((4121494106941967569 : Rat) / 210579252773616064862)
def q11EdgeS004G019082P03AtanDown : Rat := ((21519834621 : Rat) / 1099511627776)
def q11EdgeS004G019082P03AtanUp : Rat := ((10759917311 : Rat) / 549755813888)
def q11EdgeS004G019082P03AtanIndex : Nat := 2
theorem q11EdgeS004G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P03AtanArgument = q11EdgeS004G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P03AtanArgument = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43764448197500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43764448197499999999 rfl
  have hInt5 : (0 : Int) * 43764448197500000000 ≤ (83407402288058032431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83407402288058032431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P03AtanMagnitude = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hInt8 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83407402288058032431 : Int) * 43764448197500000000 = (83407402288058032431 : Int) * 43764448197500000000 := rfl
  have hBridge11 : q11EdgeS004G019082P03AtanArgument = q11EdgeS004G019082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P03AtanMagnitude = q11EdgeS004G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P03AtanMagnitude = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (43764448197500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43764448197499999999 rfl
  have hInt5 : (1 : Int) * 43764448197500000000 < (83407402288058032431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39642954090558032430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (43764448197500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 43764448197500000000 * (83407402288058032431 : Int) = (43764448197500000000 : Int) * 1 * (83407402288058032431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P03AtanMagnitude) = N3.frac (43764448197500000000) (83407402288058032431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P03AtanReduced = N3.frac (43764448197500000000) (83407402288058032431) := rfl
  have hInt14 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (43764448197500000000 : Int) * 83407402288058032431 = (43764448197500000000 : Int) * 83407402288058032431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P03AtanMagnitude) = q11EdgeS004G019082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P03AtanIndex_exact : atIdx q11EdgeS004G019082P03AtanReduced = q11EdgeS004G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P03AtanReduced = N3.frac (43764448197500000000) (83407402288058032431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (83407402288058032431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83407402288058032430 rfl
  have hInt12 : (1 : Int) * 83407402288058032431 ≤ (43764448197500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266708183291941967569 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (83407402288058032431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83407402288058032430 rfl
  have hInt24 : (3 : Int) * 83407402288058032431 ≤ (43764448197500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99893378715825902707 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (83407402288058032431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83407402288058032430 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (43764448197500000000 : Int) * 8 < (5 : Int) * 83407402288058032431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66921425860290162154 rfl
  have hBridge37 : q11EdgeS004G019082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G019082P03AtanIndex]
theorem q11EdgeS004G019082P03AtanRatio_exact : (q11EdgeS004G019082P03AtanReduced - (q11EdgeS004G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P03AtanReduced * ((q11EdgeS004G019082P03AtanIndex : Rat) / 4)) = q11EdgeS004G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P03AtanReduced = N3.frac (43764448197500000000) (83407402288058032431) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G019082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166814804576116064862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((43764448197500000000 : Int) * 2 - (1 : Int) * 83407402288058032431) * (166814804576116064862 : Int) = (4121494106941967569 : Int) * 83407402288058032431 * 2 := rfl
  have hBridge16 : (q11EdgeS004G019082P03AtanReduced - ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4121494106941967569) (166814804576116064862) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43764448197500000000 : Int) * (1 : Int) * (83407402288058032431 : Int) = (21882224098750000000 : Int) * 83407402288058032431 * 2 := rfl
  have hBridge22 : (q11EdgeS004G019082P03AtanReduced * ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21882224098750000000) (83407402288058032431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 83407402288058032431 + (21882224098750000000 : Int) * 1) * (83407402288058032431 : Int) = (105289626386808032431 : Int) * 1 * 83407402288058032431 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P03AtanReduced * ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (105289626386808032431) (83407402288058032431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (166814804576116064862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (83407402288058032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210579252773616064862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105289626386808032431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4121494106941967569 : Int) * 83407402288058032431 * (210579252773616064862 : Int) = (4121494106941967569 : Int) * 166814804576116064862 * (105289626386808032431 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P03AtanReduced - ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P03AtanReduced * ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4121494106941967569) (210579252773616064862) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P03AtanRatio = N3.frac (4121494106941967569) (210579252773616064862) := rfl
  have hInt35 : (210579252773616064862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (210579252773616064862 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4121494106941967569 : Int) * 210579252773616064862 = (4121494106941967569 : Int) * 210579252773616064862 := rfl
  have hBridge38 : ((q11EdgeS004G019082P03AtanReduced - ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P03AtanReduced * ((q11EdgeS004G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P03AtanDown_exact : rdn q11EdgeS004G019082P03AtanRatio = q11EdgeS004G019082P03AtanDown := by
  have hBridge1 : q11EdgeS004G019082P03AtanRatio = N3.frac (4121494106941967569) (210579252773616064862) := rfl
  have hInt2 : 0 < (210579252773616064862 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21519834621 : Int) * 210579252773616064862 ≤ (4121494106941967569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90980915380342409242 rfl
  have hInt4 : (4121494106941967569 : Int) * 1099511627776 < ((21519834621 : Int)+1) * 210579252773616064862 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119598337393273655619 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P03AtanRatio) = N3.frac (21519834621) 1099511627776 := root129_rdn_cert (21519834621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21519834621 : Int) * 1099511627776 = (21519834621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P03AtanRatio) = q11EdgeS004G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P03AtanUp_exact : rup q11EdgeS004G019082P03AtanRatio = q11EdgeS004G019082P03AtanUp := by
  have hBridge1 : q11EdgeS004G019082P03AtanRatio = N3.frac (4121494106941967569) (210579252773616064862) := rfl
  have hInt2 : 0 < (210579252773616064862 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21519834622 : Int)-1) * 210579252773616064862 < (4121494106941967569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90980915380342409241 rfl
  have hInt4 : (4121494106941967569 : Int) * 1099511627776 ≤ (21519834622 : Int) * 210579252773616064862 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119598337393273655620 rfl
  have hBridge5 : (rup q11EdgeS004G019082P03AtanRatio) = N3.frac (21519834622) 1099511627776 := root129_rup_cert (21519834622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P03AtanUp = N3.frac (10759917311) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21519834622 : Int) * 549755813888 = (10759917311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P03AtanRatio) = q11EdgeS004G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P03AtanH0 : Rat := ((994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G019082P03AtanH1 : Rat := ((822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G019082P03AtanH2 : Rat := ((136010009634254559229073440729319127425314964651951438898418578272415035477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G019082P03AtanH3 : Rat := ((16071729619820582052376482666381624542566832499255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G019082P03AtanH4 : Rat := ((13294016086221884209845167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P03AtanP1 : Rat := ((463103282115190213641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082P03AtanP2 : Rat := ((214464649905861455996125324842659222476881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082P03AtanP3 : Rat := ((99319283269089660150202668872292616173448200771112871573333721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082P03AtanP4 : Rat := ((45995086059243720226260903764203878991137910036583611776526902494229629120579488161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082P03AtanP5 : Rat := ((21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082P03AtanP6 : Rat := ((9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082P03AtanH6_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 6 0 = q11EdgeS004G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P03AtanH5_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 5 1 = q11EdgeS004G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-463103282115190213641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH6)) = q11EdgeS004G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 5 0 q11EdgeS004G019082P03AtanH6 q11EdgeS004G019082P03AtanH5 q11EdgeS004G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe6b78f16d87f3b9 : q11EdgeS004G019082P03AtanH4 = N3.frac (13294016086221884209845167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanH4_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 4 2 = q11EdgeS004G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH4 = N3.frac (13294016086221884209845167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe6b78f16d87f3b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-463103282115190213641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-463103282115190213641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH5) = N3.frac (-463103282115190213641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-463103282115190213641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294016086221884209845167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH5)) = N3.frac (13294016086221884209845167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294016086221884209845167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294016086221884209845167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH5)) = q11EdgeS004G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 4 1 q11EdgeS004G019082P03AtanH5 q11EdgeS004G019082P03AtanH4 q11EdgeS004G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5e8381e1eef52c2 : q11EdgeS004G019082P03AtanH3 = N3.frac (16071729619820582052376482666381624542566832499255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanH3_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 3 3 = q11EdgeS004G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH3 = N3.frac (16071729619820582052376482666381624542566832499255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5e8381e1eef52c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH4 = N3.frac (13294016086221884209845167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fe6b78f16d87f3b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-463103282115190213641 : Int) * (13294016086221884209845167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-684055831335721123435784785355524806917924783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH4) = N3.frac (-684055831335721123435784785355524806917924783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-684055831335721123435784785355524806917924783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071729619820582052376482666381624542566832499255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH4)) = N3.frac (16071729619820582052376482666381624542566832499255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071729619820582052376482666381624542566832499255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071729619820582052376482666381624542566832499255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH4)) = q11EdgeS004G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 3 2 q11EdgeS004G019082P03AtanH4 q11EdgeS004G019082P03AtanH3 q11EdgeS004G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d70b53d143a7a90 : q11EdgeS004G019082P03AtanH2 = N3.frac (136010009634254559229073440729319127425314964651951438898418578272415035477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanH2_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 2 4 = q11EdgeS004G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH2 = N3.frac (136010009634254559229073440729319127425314964651951438898418578272415035477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d70b53d143a7a90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH3 = N3.frac (16071729619820582052376482666381624542566832499255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5e8381e1eef52c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-463103282115190213641 : Int) * (16071729619820582052376482666381624542566832499255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7442870736206829768093365577119658680259081494244175389019845423337455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH3) = N3.frac (-7442870736206829768093365577119658680259081494244175389019845423337455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7442870736206829768093365577119658680259081494244175389019845423337455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136010009634254559229073440729319127425314964651951438898418578272415035477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH3)) = N3.frac (136010009634254559229073440729319127425314964651951438898418578272415035477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136010009634254559229073440729319127425314964651951438898418578272415035477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136010009634254559229073440729319127425314964651951438898418578272415035477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH3)) = q11EdgeS004G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 2 3 q11EdgeS004G019082P03AtanH3 q11EdgeS004G019082P03AtanH2 q11EdgeS004G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4cce1fd7a58d9dda : q11EdgeS004G019082P03AtanH1 = N3.frac (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanH1_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 1 5 = q11EdgeS004G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH1 = N3.frac (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cce1fd7a58d9dda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH2 = N3.frac (136010009634254559229073440729319127425314964651951438898418578272415035477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d70b53d143a7a90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-463103282115190213641 : Int) * (136010009634254559229073440729319127425314964651951438898418578272415035477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-62986681862141928069531551170155419432128791154622432108452757661995486723788104147616224341757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH2) = N3.frac (-62986681862141928069531551170155419432128791154622432108452757661995486723788104147616224341757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-62986681862141928069531551170155419432128791154622432108452757661995486723788104147616224341757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH2)) = N3.frac (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH2)) = q11EdgeS004G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 1 4 q11EdgeS004G019082P03AtanH2 q11EdgeS004G019082P03AtanH1 q11EdgeS004G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4bd4d0b744789f65 : q11EdgeS004G019082P03AtanH0 = N3.frac (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanH0_exact : hsum (-q11EdgeS004G019082P03AtanDown ^ 2) 0 6 = q11EdgeS004G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge8 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (-463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P03AtanH0 = N3.frac (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bd4d0b744789f65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P03AtanH1 = N3.frac (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cce1fd7a58d9dda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-463103282115190213641 : Int) * (822166048783963955937874762221767097863744854733847449133285660738568607965375247446397554797556489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-126915931878510433257444942276399086414714286287109104902019680930378573958564727751352125262535676556415811490891955483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH1) = N3.frac (-126915931878510433257444942276399086414714286287109104902019680930378573958564727751352125262535676556415811490891955483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-126915931878510433257444942276399086414714286287109104902019680930378573958564727751352125262535676556415811490891955483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH1)) = N3.frac (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P03AtanDown ^ 2)) * q11EdgeS004G019082P03AtanH1)) = q11EdgeS004G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P03AtanDown ^ 2) 0 5 q11EdgeS004G019082P03AtanH1 q11EdgeS004G019082P03AtanH0 q11EdgeS004G019082P03AtanH1_exact hBridge33
theorem q11EdgeS004G019082P03AtanP0_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d4f682a1a39233e : q11EdgeS004G019082P03AtanP1 = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP1_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP1 = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d4f682a1a39233e
  have hBridge2 : q11EdgeS004G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP0 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (463103282115190213641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (463103282115190213641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP0 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 0 q11EdgeS004G019082P03AtanP0 q11EdgeS004G019082P03AtanP1 q11EdgeS004G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a037fca7f1d9e105 : q11EdgeS004G019082P03AtanP2 = N3.frac (214464649905861455996125324842659222476881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP2_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP2 = N3.frac (214464649905861455996125324842659222476881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a037fca7f1d9e105
  have hBridge2 : q11EdgeS004G019082P03AtanP1 = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d4f682a1a39233e
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (463103282115190213641 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (214464649905861455996125324842659222476881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP1 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (214464649905861455996125324842659222476881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214464649905861455996125324842659222476881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (214464649905861455996125324842659222476881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP1 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 1 q11EdgeS004G019082P03AtanP1 q11EdgeS004G019082P03AtanP2 q11EdgeS004G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_14ca3f70f7755ff6 : q11EdgeS004G019082P03AtanP3 = N3.frac (99319283269089660150202668872292616173448200771112871573333721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP3_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP3 = N3.frac (99319283269089660150202668872292616173448200771112871573333721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14ca3f70f7755ff6
  have hBridge2 : q11EdgeS004G019082P03AtanP2 = N3.frac (214464649905861455996125324842659222476881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a037fca7f1d9e105
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214464649905861455996125324842659222476881 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (99319283269089660150202668872292616173448200771112871573333721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP2 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (99319283269089660150202668872292616173448200771112871573333721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99319283269089660150202668872292616173448200771112871573333721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (99319283269089660150202668872292616173448200771112871573333721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP2 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 2 q11EdgeS004G019082P03AtanP2 q11EdgeS004G019082P03AtanP3 q11EdgeS004G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0e7a1ea9872b8e83 : q11EdgeS004G019082P03AtanP4 = N3.frac (45995086059243720226260903764203878991137910036583611776526902494229629120579488161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP4_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP4 = N3.frac (45995086059243720226260903764203878991137910036583611776526902494229629120579488161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e7a1ea9872b8e83
  have hBridge2 : q11EdgeS004G019082P03AtanP3 = N3.frac (99319283269089660150202668872292616173448200771112871573333721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14ca3f70f7755ff6
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99319283269089660150202668872292616173448200771112871573333721 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (45995086059243720226260903764203878991137910036583611776526902494229629120579488161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP3 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (45995086059243720226260903764203878991137910036583611776526902494229629120579488161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45995086059243720226260903764203878991137910036583611776526902494229629120579488161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (45995086059243720226260903764203878991137910036583611776526902494229629120579488161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP3 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 3 q11EdgeS004G019082P03AtanP3 q11EdgeS004G019082P03AtanP4 q11EdgeS004G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d282c41b5afbcc1 : q11EdgeS004G019082P03AtanP5 = N3.frac (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP5_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP5 = N3.frac (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d282c41b5afbcc1
  have hBridge2 : q11EdgeS004G019082P03AtanP4 = N3.frac (45995086059243720226260903764203878991137910036583611776526902494229629120579488161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e7a1ea9872b8e83
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45995086059243720226260903764203878991137910036583611776526902494229629120579488161 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP4 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP4 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 4 q11EdgeS004G019082P03AtanP4 q11EdgeS004G019082P03AtanP5 q11EdgeS004G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e4439b6824145457 : q11EdgeS004G019082P03AtanP6 = N3.frac (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanP6_exact : (q11EdgeS004G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P03AtanP6 = N3.frac (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e4439b6824145457
  have hBridge2 : q11EdgeS004G019082P03AtanP5 = N3.frac (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2d282c41b5afbcc1
  have hBridge3 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21519834621 : Int) * (21519834621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (463103282115190213641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P03AtanDown ^ 2) = (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanDown) := pow_two q11EdgeS004G019082P03AtanDown
  have hBridge10 : (q11EdgeS004G019082P03AtanDown ^ 2) = N3.frac (463103282115190213641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21300475315206397064271672037239596841131200961832698083931763472669264754677421457350990592988020204201 : Int) * (463103282115190213641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P03AtanP5 * (q11EdgeS004G019082P03AtanDown ^ 2)) = N3.frac (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P03AtanP5 * (q11EdgeS004G019082P03AtanDown ^ 2)) = q11EdgeS004G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P03AtanDown ^ 2) 5 q11EdgeS004G019082P03AtanP5 q11EdgeS004G019082P03AtanP6 q11EdgeS004G019082P03AtanP5_exact hBridge19
def q11EdgeS004G019082P03AtanSeries : QI := ⟨((336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411 : Rat) / (5005 * 2 ^ 520)), ((336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G019082P03AtanShifted : QI := ⟨((791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107 : Rat) / (477313995361328125 * 2 ^ 520)), ((158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G019082P03AtanPositive : QI := ⟨((356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G019082P03AtanValue : QI := ⟨((597902900753 : Rat) / 549755813888), ((298951450377 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5105f9f1d82db358 : q11EdgeS004G019082P03AtanSeries.lo = N3.frac (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16c197536eab5b65 : q11EdgeS004G019082P03AtanSeries.hi = N3.frac (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanSeries_exact : atser q11EdgeS004G019082P03AtanRatio = q11EdgeS004G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P03AtanRatio q11EdgeS004G019082P03AtanDown q11EdgeS004G019082P03AtanUp q11EdgeS004G019082P03AtanH0 q11EdgeS004G019082P03AtanP6 q11EdgeS004G019082P03AtanSeries
    q11EdgeS004G019082P03AtanDown_exact q11EdgeS004G019082P03AtanUp_exact q11EdgeS004G019082P03AtanH0_exact q11EdgeS004G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03AtanDown = N3.frac (21519834621) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P03AtanUp = N3.frac (10759917311) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P03AtanH0 = N3.frac (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bd4d0b744789f65
  have hBridge7 : q11EdgeS004G019082P03AtanP6 = N3.frac (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e4439b6824145457
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21519834621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21519834621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21519834621 : Int) * (994039287131581296584271436278883172530522015952963943334901832587218955902525295204662108887590529426266305398016892994277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21391561065848362968710273498495705507436643858107307775343102654546780489338636149073532931446042472419084905670003118601094539464017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) = N3.frac (21391561065848362968710273498495705507436643858107307775343102654546780489338636149073532931446042472419084905670003118601094539464017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21519834621 : Int) * (9864320029085673290072847953916612627518606626060890992488324307428404992100691399822150401275136519577064611557537635705841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) = N3.frac (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat)) = N3.frac (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21391561065848362968710273498495705507436643858107307775343102654546780489338636149073532931446042472419084905670003118601094539464017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) - ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat))) = N3.frac (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21391561065848362968710273498495705507436643858107307775343102654546780489338636149073532931446042472419084905670003118601094539464017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (212278535674541599042804649010763732968720688193185162834257292369273637227817690303929665448029725420495959305349815146373042923721261 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (336190536426772594519456028737025125722243871874464804841068639967445939134607114887848356943767613282001567345079998418163802763991352754028386837648128382381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) + ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat))) = N3.frac (336190536426772594519456028737025125722243871874464804841068639967445939134607114887848356943767613282001567345079998418163802763991352754028386837648128382381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10759917311 : Int) * 1099511627776 - (21519834621 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G019082P03AtanUp - q11EdgeS004G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((336190536426772594519456028737025125722243871874464804841068639967445939134607114887848356943767613282001567345079998418163802763991352754028386837648128382381 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) + ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P03AtanUp - q11EdgeS004G019082P03AtanDown)) = N3.frac (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082P03AtanSeries.lo = N3.frac (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5105f9f1d82db358
  have hBridge52 : q11EdgeS004G019082P03AtanSeries.hi = N3.frac (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16c197536eab5b65
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) - ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat))) = q11EdgeS004G019082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanH0) + ((q11EdgeS004G019082P03AtanDown * q11EdgeS004G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P03AtanUp - q11EdgeS004G019082P03AtanDown)) = q11EdgeS004G019082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_440125175f1951ec : q11EdgeS004G019082P03AtanShifted.lo = N3.frac (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_316ba90ff8e3223a : q11EdgeS004G019082P03AtanShifted.hi = N3.frac (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanShifted_exact : atanS q11EdgeS004G019082P03AtanReduced = q11EdgeS004G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P03AtanReduced q11EdgeS004G019082P03AtanRatio q11EdgeS004G019082P03AtanIndex q11EdgeS004G019082P03AtanSeries q11EdgeS004G019082P03AtanShifted
    q11EdgeS004G019082P03AtanIndex_exact q11EdgeS004G019082P03AtanRatio_exact q11EdgeS004G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P03AtanSeries.lo = N3.frac (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5105f9f1d82db358
  have hBridge9 : q11EdgeS004G019082P03AtanSeries.hi = N3.frac (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16c197536eab5b65
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (336190536426772594519292574264555728690980912294726516766682725037537186559224736772724016243102193660467541502685015529590020875326233396365679594596863011411 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G019082P03AtanSeries.lo) = N3.frac (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (336190536442396946013787569855090019857358669234736538545106820577496019717532100440641283872469745327834344660734932208426442911583069872303224705606110713261 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G019082P03AtanSeries.hi) = N3.frac (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P03AtanShifted.lo = N3.frac (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440125175f1951ec
  have hBridge21 : q11EdgeS004G019082P03AtanShifted.hi = N3.frac (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_316ba90ff8e3223a
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G019082P03AtanSeries.lo) = q11EdgeS004G019082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G019082P03AtanSeries.hi) = q11EdgeS004G019082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c213192de4e8e741 : q11EdgeS004G019082P03AtanPositive.lo = N3.frac (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da400b178882fda1 : q11EdgeS004G019082P03AtanPositive.hi = N3.frac (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P03AtanPositive_exact : atanP q11EdgeS004G019082P03AtanMagnitude = q11EdgeS004G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P03AtanMagnitude q11EdgeS004G019082P03AtanReduced q11EdgeS004G019082P03AtanShifted q11EdgeS004G019082P03AtanPositive
    q11EdgeS004G019082P03AtanReduced_exact q11EdgeS004G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03AtanMagnitude = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43764448197500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43764448197499999999 rfl
  have hInt7 : (1 : Int) * 43764448197500000000 < (83407402288058032431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39642954090558032430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P03AtanShifted.lo = N3.frac (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_440125175f1951ec
  have hBridge24 : q11EdgeS004G019082P03AtanShifted.hi = N3.frac (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_316ba90ff8e3223a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (158334068441020885029904375569709547471267560659248176025396948207161814634129203232898948619836261413837862874204148081080180858586516417897851630985910814779205448253482809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P03AtanShifted.hi) = N3.frac (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (791670342203614370874803197301309278534266731319606739320344034269817151274158111761329966349969024322130111351038859578196475996317552056074852056947286827364448556861275107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P03AtanShifted.lo) = N3.frac (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P03AtanPositive.lo = N3.frac (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c213192de4e8e741
  have hBridge46 : q11EdgeS004G019082P03AtanPositive.hi = N3.frac (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da400b178882fda1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P03AtanShifted.hi) = q11EdgeS004G019082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P03AtanShifted.lo) = q11EdgeS004G019082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P03AtanValue_exact : atanI q11EdgeS004G019082P03AtanArgument = q11EdgeS004G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P03AtanArgument q11EdgeS004G019082P03AtanMagnitude q11EdgeS004G019082P03AtanPositive q11EdgeS004G019082P03AtanValue
    q11EdgeS004G019082P03AtanMagnitude_exact q11EdgeS004G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03AtanArgument = N3.frac (83407402288058032431) (43764448197500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (43764448197500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43764448197499999999 rfl
  have hInt7 : (0 : Int) * 43764448197500000000 ≤ (83407402288058032431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83407402288058032431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P03AtanPositive.lo = N3.frac (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c213192de4e8e741
  have hBridge10 : q11EdgeS004G019082P03AtanPositive.hi = N3.frac (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da400b178882fda1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1195805801506 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189214871552147555254217173673881840545395443218425126298532953896180925683050255858088702443611174727507162229623148591449878802148296974224209265363802843786796942925758464 rfl
  have hInt13 : (356363108858101268969494927271743751571608724094794636372109325718896344347753055713958961329050124174754955481303698461369357262740863480037787746316643499520459434683095239 : Int) * 1099511627776 < ((1195805801506 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138451528298256245934103114978560834591490425590485659128744512050242067337057667085726633798211831403296594851545614516572768578094830870413976346332734756213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P03AtanPositive.lo) = N3.frac (1195805801506) 1099511627776 := root129_rdn_cert (1195805801506 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1195805801508 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 946074368586067719974067904578805824020145549429414501855589302890575067502391950549720276379485486105039364101999930432111612012790114251812915662716943089444454360204443647 rfl
  have hInt17 : (1781815544291996399130384976902217311709822699666918389545609482080696413270935119621620158219965601694429363832545948287321308537348566511303911014071562940249830498114028573 : Int) * 1099511627776 ≤ (1195805801508 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 692257630665951285967533538683407551664283794615139425280798026841539897598147664169356404829629544548979421303843885108001624888425524971378012395765744910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G019082P03AtanPositive.hi) = N3.frac (1195805801508) 1099511627776 := root129_rup_cert (1195805801508 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P03AtanValue.lo = N3.frac (597902900753) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082P03AtanValue.hi = N3.frac (298951450377) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195805801506 : Int) * 549755813888 = (597902900753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P03AtanPositive.lo) = q11EdgeS004G019082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1195805801508 : Int) * 274877906944 = (298951450377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P03AtanPositive.hi) = q11EdgeS004G019082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P03 : EV := ⟨⟨((6762712137 : Rat) / 68719476736), ((108203395995 : Rat) / 1099511627776)⟩, ⟨((1092809237489 : Rat) / 2199023255552), ((1092809239963 : Rat) / 2199023255552)⟩, ⟨((597902900753 : Rat) / 549755813888), ((298951450377 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G019082P03AtU_exact : edge q11EdgeS004G019082P03U q11EdgeS004G019082Y = q11EdgeS004G019082P03 := by
  refine q11Edge082_exact q11EdgeS004G019082P03U q11EdgeS004G019082Y q11EdgeS004G019082P03LogArgument q11EdgeS004G019082P03AtanArgument q11EdgeS004G019082P03LogValue q11EdgeS004G019082P03AtanValue q11EdgeS004G019082P03
    q11EdgeS004G019082P03LogArgument_exact q11EdgeS004G019082P03AtanArgument_exact q11EdgeS004G019082P03LogValue_exact q11EdgeS004G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P03U = N3.frac (83407402288058032431) (57304692610864251250) := rfl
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
  have hInt17 : 0 < (57304692610864251250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57304692610864251249 rfl
  have hInt18 : (0 : Int) * 57304692610864251250 ≤ (83407402288058032431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83407402288058032431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P03LogValue.lo = N3.frac (1092809237489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082P03LogValue.hi = N3.frac (1092809239963) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1092809237489 : Int) * (2199023255552 : Int) = (1092809237489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) = N3.frac (1092809237489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1092809239963 : Int) * (2199023255552 : Int) = (1092809239963 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) = N3.frac (1092809239963) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P03AtanValue.lo = N3.frac (597902900753) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082P03AtanValue.hi = N3.frac (298951450377) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1092809237489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1106214018063 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1106214018063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (83407402288058032431 : Int) * (-1106214018063 : Int) * (126014351703549344468109885440000 : Int) = (-92266437621269735816818473801153 : Int) * 57304692610864251250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (-92266437621269735816818473801153) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (597902900753 : Int) * (196897424536795850731421696 : Int) = (163543065794622826516984375 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.lo) = N3.frac (163543065794622826516984375) (196897424536795850731421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-92266437621269735816818473801153 : Int) * 196897424536795850731421696 + (163543065794622826516984375 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (12401124487288873154051526198847 : Int) * 126014351703549344468109885440000 * 196897424536795850731421696 := rfl
  have hBridge57 : ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.lo)) = N3.frac (12401124487288873154051526198847) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1092809239963 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1106214015589 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1106214015589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (57304692610864251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (83407402288058032431 : Int) * (-1106214015589 : Int) * (126014351703549344468109885440000 : Int) = (-92266437414919822556162901566859 : Int) * 57304692610864251250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (-92266437414919822556162901566859) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (298951450377 : Int) * (98448712268397925365710848 : Int) = (81771532897448177159109375 : Int) * 45843754088691401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.hi) = N3.frac (81771532897448177159109375) (98448712268397925365710848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-92266437414919822556162901566859 : Int) * 98448712268397925365710848 + (81771532897448177159109375 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (12401124693813844207497098433141 : Int) * 126014351703549344468109885440000 * 98448712268397925365710848 := rfl
  have hBridge77 : ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.hi)) = N3.frac (12401124693813844207497098433141) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (108203394192 : Int) * 126014351703549344468109885440000 ≤ (12401124487288873154051526198847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43325897737892272835093459894272 rfl
  have hInt80 : (12401124487288873154051526198847 : Int) * 1099511627776 < ((108203394192 : Int)+1) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82688453965657071633016425545727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.lo))) = N3.frac (108203394192) 1099511627776 := root129_rdn_cert (108203394192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((108203395995 : Int)-1) * 126014351703549344468109885440000 < (12401124693813844207497098433141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42071227307196162049465087164415 rfl
  have hInt84 : (12401124693813844207497098433141 : Int) * 1099511627776 ≤ (108203395995 : Int) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83943124396353182418644798275584 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.hi))) = N3.frac (108203395995) 1099511627776 := root129_rup_cert (108203395995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P03.g.lo = N3.frac (6762712137) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (108203394192 : Int) * 68719476736 = (6762712137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.lo))) = q11EdgeS004G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P03.g.hi = N3.frac (108203395995) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (108203395995 : Int) * 1099511627776 = (108203395995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P03AtanValue.hi))) = q11EdgeS004G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P03.l.lo = N3.frac (1092809237489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1092809237489 : Int) * 2199023255552 = (1092809237489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.lo) = q11EdgeS004G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P03.l.hi = N3.frac (1092809239963) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1092809239963 : Int) * 2199023255552 = (1092809239963 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P03LogValue.hi) = q11EdgeS004G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P03.a.lo = N3.frac (597902900753) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (597902900753 : Int) * 549755813888 = (597902900753 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082P03AtanValue.lo = q11EdgeS004G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P03.a.hi = N3.frac (298951450377) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (298951450377 : Int) * 274877906944 = (298951450377 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G019082P03AtanValue.hi = q11EdgeS004G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P03_exact : edge (q11EdgeS004G019082X - pinnedEdge 3) q11EdgeS004G019082Y = q11EdgeS004G019082P03 := by
  rw [q11EdgeS004G019082P03U_exact]
  exact q11EdgeS004G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
