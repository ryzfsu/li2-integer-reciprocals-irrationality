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
def q11EdgeS004G019082P05U : Rat := ((138162458270683939237 : Rat) / 114609385221728502500)
def q11EdgeS004G019082P05LogArgument : Rat := ((26750172579525124841507924052859908142169 : Rat) / 13135311180902559666155453820892506250000)
def q11EdgeS004G019082P05AtanArgument : Rat := ((138162458270683939237 : Rat) / 87528896395000000000)
theorem q11EdgeS004G019082P05U_exact : q11EdgeS004G019082X - pinnedEdge 5 = q11EdgeS004G019082P05U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (28 : Int) * 229218770443457005000) * (114609385221728502500 : Int) = (138162458270683939237 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 5) = N3.frac (138162458270683939237) (114609385221728502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P05U = N3.frac (138162458270683939237) (114609385221728502500) := rfl
  have hInt9 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138162458270683939237 : Int) * 114609385221728502500 = (138162458270683939237 : Int) * 114609385221728502500 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 5) = q11EdgeS004G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P05LogArgument_exact : q11EdgeS004G019082P05U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P05LogArgument := by
  have hBridge1 : q11EdgeS004G019082P05U = N3.frac (138162458270683939237) (114609385221728502500) := rfl
  have hInt2 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138162458270683939237 : Int) * (138162458270683939237 : Int) * (13135311180902559666155453820892506250000 : Int) = (19088864875398480845482924052859908142169 : Int) * 114609385221728502500 * 114609385221728502500 := rfl
  have hBridge6 : (q11EdgeS004G019082P05U * q11EdgeS004G019082P05U) = N3.frac (19088864875398480845482924052859908142169) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05U ^ 2) = (q11EdgeS004G019082P05U * q11EdgeS004G019082P05U) := pow_two q11EdgeS004G019082P05U
  have hBridge8 : (q11EdgeS004G019082P05U ^ 2) = N3.frac (19088864875398480845482924052859908142169) (13135311180902559666155453820892506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19088864875398480845482924052859908142169 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 13135311180902559666155453820892506250000) * (13135311180902559666155453820892506250000 : Int) = (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P05U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P05LogArgument = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := rfl
  have hInt23 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 = (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P05U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P05AtanArgument_exact : q11EdgeS004G019082P05U / q11EdgeS004G019082Y = q11EdgeS004G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P05U = N3.frac (138162458270683939237) (114609385221728502500) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (138162458270683939237 : Int) * 45843754088691401 * (87528896395000000000 : Int) = (138162458270683939237 : Int) * 114609385221728502500 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P05U / q11EdgeS004G019082Y) = N3.frac (138162458270683939237) (87528896395000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P05AtanArgument = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hInt10 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (138162458270683939237 : Int) * 87528896395000000000 = (138162458270683939237 : Int) * 87528896395000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P05U / q11EdgeS004G019082Y) = q11EdgeS004G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P05LogK : Int := 1
def q11EdgeS004G019082P05LogDown : Rat := ((1119582375747 : Rat) / 1099511627776)
def q11EdgeS004G019082P05LogUp : Rat := ((279895593937 : Rat) / 274877906944)
def q11EdgeS004G019082P05LogY : Rat := ((20070747971 : Rat) / 2219094003523)
theorem q11EdgeS004G019082P05LogK_exact : logRed q11EdgeS004G019082P05LogArgument = q11EdgeS004G019082P05LogK := by
  have hBridge1 : q11EdgeS004G019082P05LogArgument = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := rfl
  have hInt2 : (13135311180902559666155453820892506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2955583215033780161718828574919274325929 : Int) * 26750172579525124841507924052859908142169 + (-6019070274501769873605899214721233516188 : Int) * 13135311180902559666155453820892506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P05LogArgument.num = (26750172579525124841507924052859908142169 : Int) ∧ q11EdgeS004G019082P05LogArgument.den = (13135311180902559666155453820892506250000 : Nat) := N3.canonical hInt2 (2955583215033780161718828574919274325929) (-6019070274501769873605899214721233516188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 26750172579525124841507924052859908142169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26750172579525124841507924052859908142169 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26750172579525124841507924052859908142169 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 13135311180902559666155453820892506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (13135311180902559666155453820892506250000 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 13135311180902559666155453820892506250000 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26750172579525124841507924052859908142169 : Int) * 1 * (26270622361805119332310907641785012500000 : Int) = (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P05LogArgument / pow2z (1 : Int)) = N3.frac (26750172579525124841507924052859908142169) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26270622361805119332310907641785012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26270622361805119332310907641785012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26750172579525124841507924052859908142169 : Int) * 3 ≤ (4 : Int) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24831971708645102804719858408560325573493 rfl
  have hBridge42 : (q11EdgeS004G019082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26270622361805119332310907641785012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26270622361805119332310907641785012499999 rfl
  have hInt45 : (2 : Int) * 26270622361805119332310907641785012500000 ≤ (26750172579525124841507924052859908142169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27709273014965135859901956875009699426507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26750172579525124841507924052859908142169 : Int) - (Nat.log2 13135311180902559666155453820892506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G019082P05LogDown_exact : rdn (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK) = q11EdgeS004G019082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogArgument = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := rfl
  have hInt10 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26750172579525124841507924052859908142169 : Int) * 1 * (26270622361805119332310907641785012500000 : Int) = (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK) = N3.frac (26750172579525124841507924052859908142169) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26270622361805119332310907641785012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1119582375747 : Int) * 26270622361805119332310907641785012500000 ≤ (26750172579525124841507924052859908142169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20551130080507228531019126917981379786144 rfl
  have hInt18 : (26750172579525124841507924052859908142169 : Int) * 1099511627776 < ((1119582375747 : Int)+1) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5719492281297890801291780723803632713855 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK)) = N3.frac (1119582375747) 1099511627776 := root129_rdn_cert (1119582375747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P05LogDown = N3.frac (1119582375747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119582375747 : Int) * 1099511627776 = (1119582375747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK)) = q11EdgeS004G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P05LogUp_exact : rup (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK) = q11EdgeS004G019082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogArgument = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := rfl
  have hInt10 : (13135311180902559666155453820892506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26270622361805119332310907641785012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26750172579525124841507924052859908142169 : Int) * 1 * (26270622361805119332310907641785012500000 : Int) = (26750172579525124841507924052859908142169 : Int) * 13135311180902559666155453820892506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK) = N3.frac (26750172579525124841507924052859908142169) (26270622361805119332310907641785012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26270622361805119332310907641785012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1119582375748 : Int)-1) * 26270622361805119332310907641785012500000 < (26750172579525124841507924052859908142169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20551130080507228531019126917981379786143 rfl
  have hInt18 : (26750172579525124841507924052859908142169 : Int) * 1099511627776 ≤ (1119582375748 : Int) * 26270622361805119332310907641785012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5719492281297890801291780723803632713856 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK)) = N3.frac (1119582375748) 1099511627776 := root129_rup_cert (1119582375748 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P05LogUp = N3.frac (279895593937) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119582375748 : Int) * 274877906944 = (279895593937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P05LogArgument / pow2z q11EdgeS004G019082P05LogK)) = q11EdgeS004G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P05LogY_exact : logCoordinate q11EdgeS004G019082P05LogDown = q11EdgeS004G019082P05LogY := by
  have hBridge1 : q11EdgeS004G019082P05LogDown = N3.frac (1119582375747) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1119582375747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (20070747971 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P05LogDown - (1 : Rat)) = N3.frac (20070747971) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1119582375747 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2219094003523 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P05LogDown + (1 : Rat)) = N3.frac (2219094003523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20070747971 : Int) * 1099511627776 * (2219094003523 : Int) = (20070747971 : Int) * 1099511627776 * (2219094003523 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P05LogDown - (1 : Rat)) / (q11EdgeS004G019082P05LogDown + (1 : Rat))) = N3.frac (20070747971) (2219094003523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P05LogDown = ((q11EdgeS004G019082P05LogDown - (1 : Rat)) / (q11EdgeS004G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P05LogDown = N3.frac (20070747971) (2219094003523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt23 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20070747971 : Int) * 2219094003523 = (20070747971 : Int) * 2219094003523 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P05LogDown = q11EdgeS004G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P05LogH0 : Rat := ((10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252 : Rat) / 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785)
def q11EdgeS004G019082P05LogH1 : Rat := ((679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387 : Rat) / 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665)
def q11EdgeS004G019082P05LogH2 : Rat := ((82758538249276836731271614916351162418134990868414939614893197665903810605152 : Rat) / 413768512557284225801786329065355433052689417105799898433830443941120316500385)
def q11EdgeS004G019082P05LogH3 : Rat := ((2400853317576939354634208892507853567596923860192415 : Rat) / 16804903930967157857632410920367697108153556973663813)
def q11EdgeS004G019082P05LogH4 : Rat := ((54171785675506138306078388 : Rat) / 487513441450701897304741371)
def q11EdgeS004G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P05LogP1 : Rat := ((402834924115400616841 : Rat) / 4924378196471736336411529)
def q11EdgeS004G019082P05LogP2 : Rat := ((162275976087060573442712012535283292819281 : Rat) / 24249500621886230674794243752334339261404844117841)
def q11EdgeS004G019082P05LogP3 : Rat := ((65370430512783611225113467617358041803817023637670653338111321 : Rat) / 119413712137744365310760845329106907085913251689985540673544139665546988889)
def q11EdgeS004G019082P05LogP4 : Rat := ((26333492415008255060651087290348513724089050209899610010572291378196126177325356961 : Rat) / 588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281)
def q11EdgeS004G019082P05LogP5 : Rat := ((10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201 : Rat) / 2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649)
def q11EdgeS004G019082P05LogP6 : Rat := ((4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041 : Rat) / 14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321)
theorem q11EdgeS004G019082P05LogH6_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 6 0 = q11EdgeS004G019082P05LogH6 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P05LogH5_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 5 1 = q11EdgeS004G019082P05LogH5 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4924378196471736336411529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH6)) = q11EdgeS004G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 5 0 q11EdgeS004G019082P05LogH6 q11EdgeS004G019082P05LogH5 q11EdgeS004G019082P05LogH6_exact hBridge32
theorem q11EdgeS004G019082P05LogH4_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 4 2 = q11EdgeS004G019082P05LogH4 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH4 = N3.frac (54171785675506138306078388) (487513441450701897304741371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54168160161189099700526819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (1 : Int) * (54168160161189099700526819 : Int) = (402834924115400616841 : Int) * 4924378196471736336411529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH5) = N3.frac (402834924115400616841) (54168160161189099700526819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54168160161189099700526819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (487513441450701897304741371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54168160161189099700526819 + (402834924115400616841 : Int) * 9) * (487513441450701897304741371 : Int) = (54171785675506138306078388 : Int) * 9 * 54168160161189099700526819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH5)) = N3.frac (54171785675506138306078388) (487513441450701897304741371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487513441450701897304741371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487513441450701897304741371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54171785675506138306078388 : Int) * 487513441450701897304741371 = (54171785675506138306078388 : Int) * 487513441450701897304741371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH5)) = q11EdgeS004G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 4 1 q11EdgeS004G019082P05LogH5 q11EdgeS004G019082P05LogH4 q11EdgeS004G019082P05LogH5_exact hBridge32
theorem q11EdgeS004G019082P05LogH3_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 3 3 = q11EdgeS004G019082P05LogH3 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH3 = N3.frac (2400853317576939354634208892507853567596923860192415) (16804903930967157857632410920367697108153556973663813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH4 = N3.frac (54171785675506138306078388) (487513441450701897304741371) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487513441450701897304741371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2400700561566736836804630131481099586879079567666259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (54171785675506138306078388 : Int) * (2400700561566736836804630131481099586879079567666259 : Int) = (21822287171788261368394432393425816834898932308 : Int) * 4924378196471736336411529 * 487513441450701897304741371 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH4) = N3.frac (21822287171788261368394432393425816834898932308) (2400700561566736836804630131481099586879079567666259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2400700561566736836804630131481099586879079567666259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16804903930967157857632410920367697108153556973663813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2400700561566736836804630131481099586879079567666259 + (21822287171788261368394432393425816834898932308 : Int) * 7) * (16804903930967157857632410920367697108153556973663813 : Int) = (2400853317576939354634208892507853567596923860192415 : Int) * 7 * 2400700561566736836804630131481099586879079567666259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH4)) = N3.frac (2400853317576939354634208892507853567596923860192415) (16804903930967157857632410920367697108153556973663813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16804903930967157857632410920367697108153556973663813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16804903930967157857632410920367697108153556973663813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2400853317576939354634208892507853567596923860192415 : Int) * 16804903930967157857632410920367697108153556973663813 = (2400853317576939354634208892507853567596923860192415 : Int) * 16804903930967157857632410920367697108153556973663813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH4)) = q11EdgeS004G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 3 2 q11EdgeS004G019082P05LogH4 q11EdgeS004G019082P05LogH3 q11EdgeS004G019082P05LogH4_exact hBridge32
theorem q11EdgeS004G019082P05LogH2_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 2 4 = q11EdgeS004G019082P05LogH2 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH2 = N3.frac (82758538249276836731271614916351162418134990868414939614893197665903810605152) (413768512557284225801786329065355433052689417105799898433830443941120316500385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH3 = N3.frac (2400853317576939354634208892507853567596923860192415) (16804903930967157857632410920367697108153556973663813) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16804903930967157857632410920367697108153556973663813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82753702511456845160357265813071086610537883421159979686766088788224063300077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (2400853317576939354634208892507853567596923860192415 : Int) * (82753702511456845160357265813071086610537883421159979686766088788224063300077 : Int) = (967147563998314182869820656015161519421489450991985625421775535949461015 : Int) * 4924378196471736336411529 * 16804903930967157857632410920367697108153556973663813 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH3) = N3.frac (967147563998314182869820656015161519421489450991985625421775535949461015) (82753702511456845160357265813071086610537883421159979686766088788224063300077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82753702511456845160357265813071086610537883421159979686766088788224063300077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (413768512557284225801786329065355433052689417105799898433830443941120316500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82753702511456845160357265813071086610537883421159979686766088788224063300077 + (967147563998314182869820656015161519421489450991985625421775535949461015 : Int) * 5) * (413768512557284225801786329065355433052689417105799898433830443941120316500385 : Int) = (82758538249276836731271614916351162418134990868414939614893197665903810605152 : Int) * 5 * 82753702511456845160357265813071086610537883421159979686766088788224063300077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH3)) = N3.frac (82758538249276836731271614916351162418134990868414939614893197665903810605152) (413768512557284225801786329065355433052689417105799898433830443941120316500385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (413768512557284225801786329065355433052689417105799898433830443941120316500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (413768512557284225801786329065355433052689417105799898433830443941120316500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82758538249276836731271614916351162418134990868414939614893197665903810605152 : Int) * 413768512557284225801786329065355433052689417105799898433830443941120316500385 = (82758538249276836731271614916351162418134990868414939614893197665903810605152 : Int) * 413768512557284225801786329065355433052689417105799898433830443941120316500385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH3)) = q11EdgeS004G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 2 3 q11EdgeS004G019082P05LogH3 q11EdgeS004G019082P05LogH2 q11EdgeS004G019082P05LogH3_exact hBridge32
theorem q11EdgeS004G019082P05LogH1_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 1 5 = q11EdgeS004G019082P05LogH1 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH1 = N3.frac (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387) (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH2 = N3.frac (82758538249276836731271614916351162418134990868414939614893197665903810605152) (413768512557284225801786329065355433052689417105799898433830443941120316500385) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (413768512557284225801786329065355433052689417105799898433830443941120316500385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (82758538249276836731271614916351162418134990868414939614893197665903810605152 : Int) * (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) = (33338029475548913942428248599147577385682206028238781311251076845359780937417041106054978292564832 : Int) * 4924378196471736336411529 * 413768512557284225801786329065355433052689417105799898433830443941120316500385 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH2) = N3.frac (33338029475548913942428248599147577385682206028238781311251076845359780937417041106054978292564832) (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 + (33338029475548913942428248599147577385682206028238781311251076845359780937417041106054978292564832 : Int) * 3) * (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) = (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387 : Int) * 3 * 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH2)) = N3.frac (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387) (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387 : Int) * 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 = (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387 : Int) * 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH2)) = q11EdgeS004G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 1 4 q11EdgeS004G019082P05LogH2 q11EdgeS004G019082P05LogH1 q11EdgeS004G019082P05LogH2_exact hBridge32
theorem q11EdgeS004G019082P05LogH0_exact : hsum (q11EdgeS004G019082P05LogY ^ 2) 0 6 = q11EdgeS004G019082P05LogH0 := by
  have hBridge1 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt2 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge6 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge8 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P05LogH0 = N3.frac (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252) (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P05LogH1 = N3.frac (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387) (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665) := rfl
  have hInt19 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (402834924115400616841 : Int) * (679217551904019643830368498146877587178374311371246939303569643901223104067513492444825143384441544387 : Int) * (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) = (273612550979103932975871363768397218322788229143290744807416587776621496493484748481737503965783627020530596212566481221467 : Int) * 4924378196471736336411529 * 2037552641623632284749278209694835318802965887495656101566775178473133232859728226211157265218446938665 := rfl
  have hBridge23 : ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH1) = N3.frac (273612550979103932975871363768397218322788229143290744807416587776621496493484748481737503965783627020530596212566481221467) (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 + (273612550979103932975871363768397218322788229143290744807416587776621496493484748481737503965783627020530596212566481221467 : Int) * 1) * (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) = (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252 : Int) * 1 * 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH1)) = N3.frac (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252) (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252 : Int) * 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 = (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252 : Int) * 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P05LogY ^ 2) * q11EdgeS004G019082P05LogH1)) = q11EdgeS004G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 0 5 q11EdgeS004G019082P05LogH1 q11EdgeS004G019082P05LogH0 q11EdgeS004G019082P05LogH1_exact hBridge32
theorem q11EdgeS004G019082P05LogP0_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P05LogP0 := by
  have hBridge1 : q11EdgeS004G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P05LogP1_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P05LogP1 := by
  have hBridge1 : q11EdgeS004G019082P05LogP1 = N3.frac (402834924115400616841) (4924378196471736336411529) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (402834924115400616841 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 1 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP0 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402834924115400616841 : Int) * 4924378196471736336411529 = (402834924115400616841 : Int) * 4924378196471736336411529 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP0 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 0 q11EdgeS004G019082P05LogP0 q11EdgeS004G019082P05LogP1 q11EdgeS004G019082P05LogP0_exact hBridge19
theorem q11EdgeS004G019082P05LogP2_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P05LogP2 := by
  have hBridge1 : q11EdgeS004G019082P05LogP2 = N3.frac (162275976087060573442712012535283292819281) (24249500621886230674794243752334339261404844117841) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP1 = N3.frac (402834924115400616841) (4924378196471736336411529) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24249500621886230674794243752334339261404844117841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402834924115400616841 : Int) * (402834924115400616841 : Int) * (24249500621886230674794243752334339261404844117841 : Int) = (162275976087060573442712012535283292819281 : Int) * 4924378196471736336411529 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP1 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (162275976087060573442712012535283292819281) (24249500621886230674794243752334339261404844117841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24249500621886230674794243752334339261404844117841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24249500621886230674794243752334339261404844117841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162275976087060573442712012535283292819281 : Int) * 24249500621886230674794243752334339261404844117841 = (162275976087060573442712012535283292819281 : Int) * 24249500621886230674794243752334339261404844117841 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP1 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 1 q11EdgeS004G019082P05LogP1 q11EdgeS004G019082P05LogP2 q11EdgeS004G019082P05LogP1_exact hBridge19
theorem q11EdgeS004G019082P05LogP3_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P05LogP3 := by
  have hBridge1 : q11EdgeS004G019082P05LogP3 = N3.frac (65370430512783611225113467617358041803817023637670653338111321) (119413712137744365310760845329106907085913251689985540673544139665546988889) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP2 = N3.frac (162275976087060573442712012535283292819281) (24249500621886230674794243752334339261404844117841) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (24249500621886230674794243752334339261404844117841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119413712137744365310760845329106907085913251689985540673544139665546988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162275976087060573442712012535283292819281 : Int) * (402834924115400616841 : Int) * (119413712137744365310760845329106907085913251689985540673544139665546988889 : Int) = (65370430512783611225113467617358041803817023637670653338111321 : Int) * 24249500621886230674794243752334339261404844117841 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP2 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (65370430512783611225113467617358041803817023637670653338111321) (119413712137744365310760845329106907085913251689985540673544139665546988889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119413712137744365310760845329106907085913251689985540673544139665546988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119413712137744365310760845329106907085913251689985540673544139665546988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65370430512783611225113467617358041803817023637670653338111321 : Int) * 119413712137744365310760845329106907085913251689985540673544139665546988889 = (65370430512783611225113467617358041803817023637670653338111321 : Int) * 119413712137744365310760845329106907085913251689985540673544139665546988889 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP2 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 2 q11EdgeS004G019082P05LogP2 q11EdgeS004G019082P05LogP3 q11EdgeS004G019082P05LogP2_exact hBridge19
theorem q11EdgeS004G019082P05LogP4_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P05LogP4 := by
  have hBridge1 : q11EdgeS004G019082P05LogP4 = N3.frac (26333492415008255060651087290348513724089050209899610010572291378196126177325356961) (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP3 = N3.frac (65370430512783611225113467617358041803817023637670653338111321) (119413712137744365310760845329106907085913251689985540673544139665546988889) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (119413712137744365310760845329106907085913251689985540673544139665546988889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65370430512783611225113467617358041803817023637670653338111321 : Int) * (402834924115400616841 : Int) * (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 : Int) = (26333492415008255060651087290348513724089050209899610010572291378196126177325356961 : Int) * 119413712137744365310760845329106907085913251689985540673544139665546988889 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP3 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (26333492415008255060651087290348513724089050209899610010572291378196126177325356961) (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26333492415008255060651087290348513724089050209899610010572291378196126177325356961 : Int) * 588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 = (26333492415008255060651087290348513724089050209899610010572291378196126177325356961 : Int) * 588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP3 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 3 q11EdgeS004G019082P05LogP3 q11EdgeS004G019082P05LogP4 q11EdgeS004G019082P05LogP3_exact hBridge19
theorem q11EdgeS004G019082P05LogP5_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P05LogP5 := by
  have hBridge1 : q11EdgeS004G019082P05LogP5 = N3.frac (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201) (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP4 = N3.frac (26333492415008255060651087290348513724089050209899610010572291378196126177325356961) (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26333492415008255060651087290348513724089050209899610010572291378196126177325356961 : Int) * (402834924115400616841 : Int) * (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 : Int) = (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201 : Int) * 588038280410860688239329930647860120866656821788068138980310296817643068646386212470752457494501281 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP4 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201) (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201 : Int) * 2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 = (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201 : Int) * 2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP4 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 4 q11EdgeS004G019082P05LogP4 q11EdgeS004G019082P05LogP5 q11EdgeS004G019082P05LogP4_exact hBridge19
theorem q11EdgeS004G019082P05LogP6_exact : (q11EdgeS004G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P05LogP6 := by
  have hBridge1 : q11EdgeS004G019082P05LogP6 = N3.frac (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041) (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321) := rfl
  have hBridge2 : q11EdgeS004G019082P05LogP5 = N3.frac (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201) (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649) := rfl
  have hBridge3 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hInt4 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge8 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge10 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge9.trans hBridge8
  have hInt11 : (2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10608050418693328154999743539231104799939923260164523921274763713746872702203889673397319504849913180201 : Int) * (402834924115400616841 : Int) * (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 : Int) = (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041 : Int) * 2895722886745975318830064741308175414003088323315557537916780346577621964083051016384107235308187841143797138526501033668649 * 4924378196471736336411529 := rfl
  have hBridge15 : (q11EdgeS004G019082P05LogP5 * (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041) (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041 : Int) * 14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 = (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041 : Int) * 14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 := rfl
  have hBridge19 : (q11EdgeS004G019082P05LogP5 * (q11EdgeS004G019082P05LogY ^ 2)) = q11EdgeS004G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05LogY ^ 2) 5 q11EdgeS004G019082P05LogP5 q11EdgeS004G019082P05LogP6 q11EdgeS004G019082P05LogP5_exact hBridge19
def q11EdgeS004G019082P05LogPositive : QI := ⟨((391006571933 : Rat) / 549755813888), ((195503285967 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P05LogPositive_exact : logPos q11EdgeS004G019082P05LogArgument q11EdgeS004G019082P05LogK = q11EdgeS004G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P05LogArgument q11EdgeS004G019082P05LogK q11EdgeS004G019082P05LogDown q11EdgeS004G019082P05LogUp q11EdgeS004G019082P05LogY q11EdgeS004G019082P05LogH0 q11EdgeS004G019082P05LogP6 q11EdgeS004G019082P05LogPositive
    q11EdgeS004G019082P05LogDown_exact q11EdgeS004G019082P05LogUp_exact q11EdgeS004G019082P05LogY_exact q11EdgeS004G019082P05LogH0_exact q11EdgeS004G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05LogDown = N3.frac (1119582375747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P05LogUp = N3.frac (279895593937) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G019082P05LogY = N3.frac (20070747971) (2219094003523) := rfl
  have hBridge7 : q11EdgeS004G019082P05LogH0 = N3.frac (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252) (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785) := rfl
  have hBridge8 : q11EdgeS004G019082P05LogP6 = N3.frac (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041) (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1119582375747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119582375746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2219094003523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219094003522 rfl
  have hInt15 : (0 : Int) * 2219094003523 ≤ (20070747971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20070747971 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20070747971 : Int) * (10033953415125783583679150199996596206739023828517550159626451317479236727044265256519413307846836653190277615590538648143090252 : Int) * (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) = (201388950147744341571913412591585927523313559032739271804213323898226667373952367724472809170577295135787195130040521539015011592998878692 : Int) * 2219094003523 * 10033679802574804479746174328632827809520701040288406868881643900891460105547771771770931570342870869563257084994326081661868785 := rfl
  have hBridge21 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0) = N3.frac (201388950147744341571913412591585927523313559032739271804213323898226667373952367724472809170577295135787195130040521539015011592998878692) (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (201388950147744341571913412591585927523313559032739271804213323898226667373952367724472809170577295135787195130040521539015011592998878692 : Int) * (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) = (402777900295488683143826825183171855046627118065478543608426647796453334747904735448945618341154590271574390260081043078030023185997757384 : Int) * 1 * 22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) = N3.frac (402777900295488683143826825183171855046627118065478543608426647796453334747904735448945618341154590271574390260081043078030023185997757384) (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31643469736512637918639014721927614024174621469307529131009890266333057403303594758062115742273264382652697803586463491642035759992160625120413108106356121572883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20070747971 : Int) * (4273293185426670588424020294943855983143908167841191265288091207405387075842891590256427392999493106288508811844491388365041 : Int) * (31643469736512637918639014721927614024174621469307529131009890266333057403303594758062115742273264382652697803586463491642035759992160625120413108106356121572883 : Int) = (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 2219094003523 * 14259634646516075956657482344877370549950405445570242065575377820547935933093963782413940705904730162737735959027161403703198753520937561214689454321 := rfl
  have hBridge31 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) = N3.frac (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811) (31643469736512637918639014721927614024174621469307529131009890266333057403303594758062115742273264382652697803586463491642035759992160625120413108106356121572883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2219094003523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (20070747971 : Int) * (20070747971 : Int) * (4924378196471736336411529 : Int) = (402834924115400616841 : Int) * 2219094003523 * 2219094003523 := rfl
  have hBridge36 : (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) = N3.frac (402834924115400616841) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G019082P05LogY ^ 2) = (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogY) := pow_two q11EdgeS004G019082P05LogY
  have hBridge38 : (q11EdgeS004G019082P05LogY ^ 2) = N3.frac (402834924115400616841) (4924378196471736336411529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4924378196471736336411529 - (402834924115400616841 : Int) * 1) * (4924378196471736336411529 : Int) = (4923975361547620935794688 : Int) * 1 * 4924378196471736336411529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2)) = N3.frac (4923975361547620935794688) (4924378196471736336411529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31643469736512637918639014721927614024174621469307529131009890266333057403303594758062115742273264382652697803586463491642035759992160625120413108106356121572883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4924378196471736336411529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31640881167109258381337391859427046785739265578826259262935797521050097755650015955490941315588923649280036003474859907058509057640242434279054419851112691531776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4923975361547620935794688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 4924378196471736336411529 * (31640881167109258381337391859427046785739265578826259262935797521050097755650015955490941315588923649280036003474859907058509057640242434279054419851112691531776 : Int) = (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 31643469736512637918639014721927614024174621469307529131009890266333057403303594758062115742273264382652697803586463491642035759992160625120413108106356121572883 * (4923975361547620935794688 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))) = N3.frac (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811) (31640881167109258381337391859427046785739265578826259262935797521050097755650015955490941315588923649280036003474859907058509057640242434279054419851112691531776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31640881167109258381337391859427046785739265578826259262935797521050097755650015955490941315588923649280036003474859907058509057640242434279054419851112691531776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * (15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 : Int) = (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 1 * 31640881167109258381337391859427046785739265578826259262935797521050097755650015955490941315588923649280036003474859907058509057640242434279054419851112691531776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2)))) = N3.frac (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811) (15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G019082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G019082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((279895593937 : Int) * 1099511627776 - (1119582375747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1119582375747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1119582375747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1119582375747 : Int) = (1 : Int) * 1099511627776 * (1119582375747 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) / q11EdgeS004G019082P05LogDown) = N3.frac (1) (1119582375747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((402777900295488683143826825183171855046627118065478543608426647796453334747904735448945618341154590271574390260081043078030023185997757384 : Int) * 15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 - (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555) * (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) = (30049522079255613726238996440218100653368968417297605488707510791962969399704178956083806349768335859947390654248042984823991800515943931648034040191654384136757 : Int) * 22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 * 15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) = N3.frac (30049522079255613726238996440218100653368968417297605488707510791962969399704178956083806349768335859947390654248042984823991800515943931648034040191654384136757) (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G019082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((30049522079255613726238996440218100653368968417297605488707510791962969399704178956083806349768335859947390654248042984823991800515943931648034040191654384136757 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) * (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Int) = (112673603971337648289187548020789868303500961026956747435249976307140247625429342143169536143445477219211256226492820497282709648437666434263617753121504516353926347824739396133 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogK : Rat) * L2.lo)) = N3.frac (112673603971337648289187548020789868303500961026956747435249976307140247625429342143169536143445477219211256226492820497282709648437666434263617753121504516353926347824739396133) (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((402777900295488683143826825183171855046627118065478543608426647796453334747904735448945618341154590271574390260081043078030023185997757384 : Int) * 15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 + (85768190530890475481896781422407219032601805060708917038003879331494612826943339499912153467753395867068575575943446300554619658081811 : Int) * 22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555) * (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) = (30049522079255613726239014451538112140368819615621704194223507638342032148576756936898465963637029518048685635800271213037123884916814879771757156661782581317067 : Int) * 22265678683163587116648893157768908554913982927239191717230100089674865234301041003951043574107434611740540491239753752294373835275553729555 * 15820440583554629190668695929713523392869632789413129631467898760525048877825007977745470657794461824640018001737429953529254528820121217139527209925556345765888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) = N3.frac (30049522079255613726239014451538112140368819615621704194223507638342032148576756936898465963637029518048685635800271213037123884916814879771757156661782581317067) (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1119582375747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30049522079255613726239014451538112140368819615621704194223507638342032148576756936898465963637029518048685635800271213037123884916814879771757156661782581317067 : Int) * 1119582375747 + (1 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) * (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) = (30049522080739333278509473835533130740742589398994817239798794732567135424670200248677845916598576982750550503452290863709430570763274932520271591248616867990987 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 * 1119582375747 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) / q11EdgeS004G019082P05LogDown)) = N3.frac (30049522080739333278509473835533130740742589398994817239798794732567135424670200248677845916598576982750550503452290863709430570763274932520271591248616867990987) (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G019082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((30049522080739333278509473835533130740742589398994817239798794732567135424670200248677845916598576982750550503452290863709430570763274932520271591248616867990987 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240) * (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Int) = (112673603971479146812320980757814963876200873484834586686514795965752741582593167241440826893853827873857789645937158949666956537593031533788383652453844300180170736122982290907 : Int) * 1661146261273236065020213072619919956251311442888378611304129369855130132171625837663274419068418491587201890182430145120571725526112727799650357042183416305418240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) / q11EdgeS004G019082P05LogDown)) + ((q11EdgeS004G019082P05LogK : Rat) * L2.hi)) = N3.frac (112673603971479146812320980757814963876200873484834586686514795965752741582593167241440826893853827873857789645937158949666956537593031533788383652453844300180170736122982290907) (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (782013143866 : Int) * 158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 ≤ (112673603971337648289187548020789868303500961026956747435249976307140247625429342143169536143445477219211256226492820497282709648437666434263617753121504516353926347824739396133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149814870279136434342172829789399166296004919217834935217021746152886533400806393028677983928343821116179841013581518703945625715046962668228421629353052441593970205190109790208 rfl
  have hInt114 : (112673603971337648289187548020789868303500961026956747435249976307140247625429342143169536143445477219211256226492820497282709648437666434263617753121504516353926347824739396133 : Int) * 1099511627776 < ((782013143866 : Int)+1) * 158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8604382237918701863520708172553039004451265444829345798768179408553947038534755124939342719263838375092311904512176471279796717481793263592481866643748582406029794809890209791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogK : Rat) * L2.lo))) = N3.frac (782013143866) 1099511627776 := root129_rdn_cert (782013143866 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((782013143868 : Int)-1) * 158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 < (112673603971479146812320980757814963876200873484834586686514795965752741582593167241440826893853827873857789645937158949666956537593031533788383652453844300180170736122982290907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146974889260421918869549068728698654729512804271017583885339669043607003064295301505118822274541339553735629303959788843799925624573804736644985446874176344180421998777133432831 rfl
  have hInt118 : (112673603971479146812320980757814963876200873484834586686514795965752741582593167241440826893853827873857789645937158949666956537593031533788383652453844300180170736122982290907 : Int) * 1099511627776 ≤ (782013143868 : Int) * 158419252517055136205693537961952205300456184662664281015789925561440480439341148153617326647607659491272152918093695175225422432528755931820903495996801024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11444363256633217336144469233253550570943380391646697130450256517833477375045846648498504373066319937536523614133906331425496807954951195175918049122624679819578001222866567168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) / q11EdgeS004G019082P05LogDown)) + ((q11EdgeS004G019082P05LogK : Rat) * L2.hi))) = N3.frac (782013143868) 1099511627776 := root129_rup_cert (782013143868 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G019082P05LogPositive.lo = N3.frac (391006571933) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G019082P05LogPositive.hi = N3.frac (195503285967) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (782013143866 : Int) * 549755813888 = (391006571933 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogK : Rat) * L2.lo))) = q11EdgeS004G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (782013143868 : Int) * 274877906944 = (195503285967 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P05LogY * q11EdgeS004G019082P05LogP6) / ((1 : Rat) - (q11EdgeS004G019082P05LogY ^ 2))))) + ((q11EdgeS004G019082P05LogUp - q11EdgeS004G019082P05LogDown) / q11EdgeS004G019082P05LogDown)) + ((q11EdgeS004G019082P05LogK : Rat) * L2.hi))) = q11EdgeS004G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G019082P05LogValue : QI := ⟨((391006571933 : Rat) / 549755813888), ((195503285967 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P05LogValue_exact : logI q11EdgeS004G019082P05LogArgument = q11EdgeS004G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P05LogArgument q11EdgeS004G019082P05LogK q11EdgeS004G019082P05LogPositive q11EdgeS004G019082P05LogValue q11EdgeS004G019082P05LogK_exact q11EdgeS004G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05LogArgument = N3.frac (26750172579525124841507924052859908142169) (13135311180902559666155453820892506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13135311180902559666155453820892506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13135311180902559666155453820892506249999 rfl
  have hInt7 : (0 : Int) * 13135311180902559666155453820892506250000 < (26750172579525124841507924052859908142169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26750172579525124841507924052859908142168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P05LogPositive.lo = N3.frac (391006571933) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G019082P05LogPositive.hi = N3.frac (195503285967) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G019082P05LogValue.lo = N3.frac (391006571933) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G019082P05LogValue.hi = N3.frac (195503285967) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (391006571933 : Int) * 549755813888 = (391006571933 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G019082P05LogPositive.lo = q11EdgeS004G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195503285967 : Int) * 274877906944 = (195503285967 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G019082P05LogPositive.hi = q11EdgeS004G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P05AtanMagnitude : Rat := ((138162458270683939237 : Rat) / 87528896395000000000)
def q11EdgeS004G019082P05AtanReduced : Rat := ((87528896395000000000 : Rat) / 138162458270683939237)
def q11EdgeS004G019082P05AtanRatio : Rat := ((-64371789232051817711 : Rat) / 815236522267735756948)
def q11EdgeS004G019082P05AtanDown : Rat := ((-21704600085 : Rat) / 274877906944)
def q11EdgeS004G019082P05AtanUp : Rat := ((-86818400339 : Rat) / 1099511627776)
def q11EdgeS004G019082P05AtanIndex : Nat := 3
theorem q11EdgeS004G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P05AtanArgument = q11EdgeS004G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P05AtanArgument = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt5 : (0 : Int) * 87528896395000000000 ≤ (138162458270683939237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138162458270683939237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P05AtanMagnitude = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hInt8 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138162458270683939237 : Int) * 87528896395000000000 = (138162458270683939237 : Int) * 87528896395000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P05AtanArgument = q11EdgeS004G019082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P05AtanMagnitude = q11EdgeS004G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P05AtanMagnitude = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt5 : (1 : Int) * 87528896395000000000 < (138162458270683939237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50633561875683939236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87528896395000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87528896395000000000 * (138162458270683939237 : Int) = (87528896395000000000 : Int) * 1 * (138162458270683939237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P05AtanMagnitude) = N3.frac (87528896395000000000) (138162458270683939237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P05AtanReduced = N3.frac (87528896395000000000) (138162458270683939237) := rfl
  have hInt14 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87528896395000000000 : Int) * 138162458270683939237 = (87528896395000000000 : Int) * 138162458270683939237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P05AtanMagnitude) = q11EdgeS004G019082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P05AtanIndex_exact : atIdx q11EdgeS004G019082P05AtanReduced = q11EdgeS004G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P05AtanReduced = N3.frac (87528896395000000000) (138162458270683939237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (138162458270683939237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138162458270683939236 rfl
  have hInt12 : (1 : Int) * 138162458270683939237 ≤ (87528896395000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562068712889316060763 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (138162458270683939237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138162458270683939236 rfl
  have hInt24 : (3 : Int) * 138162458270683939237 ≤ (87528896395000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285743796347948182289 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (138162458270683939237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138162458270683939236 rfl
  have hInt36 : (5 : Int) * 138162458270683939237 ≤ (87528896395000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9418879806580303815 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G019082P05AtanIndex]
theorem q11EdgeS004G019082P05AtanRatio_exact : (q11EdgeS004G019082P05AtanReduced - (q11EdgeS004G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P05AtanReduced * ((q11EdgeS004G019082P05AtanIndex : Rat) / 4)) = q11EdgeS004G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P05AtanReduced = N3.frac (87528896395000000000) (138162458270683939237) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G019082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G019082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (552649833082735756948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87528896395000000000 : Int) * 4 - (3 : Int) * 138162458270683939237) * (552649833082735756948 : Int) = (-64371789232051817711 : Int) * 138162458270683939237 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082P05AtanReduced - ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-64371789232051817711) (552649833082735756948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87528896395000000000 : Int) * (3 : Int) * (138162458270683939237 : Int) = (65646672296250000000 : Int) * 138162458270683939237 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082P05AtanReduced * ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (65646672296250000000) (138162458270683939237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 138162458270683939237 + (65646672296250000000 : Int) * 1) * (138162458270683939237 : Int) = (203809130566933939237 : Int) * 1 * 138162458270683939237 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P05AtanReduced * ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (203809130566933939237) (138162458270683939237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (552649833082735756948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (138162458270683939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (815236522267735756948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203809130566933939237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-64371789232051817711 : Int) * 138162458270683939237 * (815236522267735756948 : Int) = (-64371789232051817711 : Int) * 552649833082735756948 * (203809130566933939237 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P05AtanReduced - ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P05AtanReduced * ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-64371789232051817711) (815236522267735756948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P05AtanRatio = N3.frac (-64371789232051817711) (815236522267735756948) := rfl
  have hInt35 : (815236522267735756948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (815236522267735756948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-64371789232051817711 : Int) * 815236522267735756948 = (-64371789232051817711 : Int) * 815236522267735756948 := rfl
  have hBridge38 : ((q11EdgeS004G019082P05AtanReduced - ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P05AtanReduced * ((q11EdgeS004G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P05AtanDown_exact : rdn q11EdgeS004G019082P05AtanRatio = q11EdgeS004G019082P05AtanDown := by
  have hBridge1 : q11EdgeS004G019082P05AtanRatio = N3.frac (-64371789232051817711) (815236522267735756948) := rfl
  have hInt2 : 0 < (815236522267735756948 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86818400340 : Int) * 815236522267735756948 ≤ (-64371789232051817711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 642724528243164221584 rfl
  have hInt4 : (-64371789232051817711 : Int) * 1099511627776 < ((-86818400340 : Int)+1) * 815236522267735756948 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172511994024571535363 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P05AtanRatio) = N3.frac (-86818400340) 1099511627776 := root129_rdn_cert (-86818400340 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86818400340 : Int) * 274877906944 = (-21704600085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P05AtanRatio) = q11EdgeS004G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P05AtanUp_exact : rup q11EdgeS004G019082P05AtanRatio = q11EdgeS004G019082P05AtanUp := by
  have hBridge1 : q11EdgeS004G019082P05AtanRatio = N3.frac (-64371789232051817711) (815236522267735756948) := rfl
  have hInt2 : 0 < (815236522267735756948 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86818400339 : Int)-1) * 815236522267735756948 < (-64371789232051817711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642724528243164221583 rfl
  have hInt4 : (-64371789232051817711 : Int) * 1099511627776 ≤ (-86818400339 : Int) * 815236522267735756948 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172511994024571535364 rfl
  have hBridge5 : (rup q11EdgeS004G019082P05AtanRatio) = N3.frac (-86818400339) 1099511627776 := root129_rup_cert (-86818400339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P05AtanUp = N3.frac (-86818400339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86818400339 : Int) * 1099511627776 = (-86818400339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P05AtanRatio) = q11EdgeS004G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P05AtanH0 : Rat := ((27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111 : Rat) / (11 * 2 ^ 380))
def q11EdgeS004G019082P05AtanH1 : Rat := ((357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691 : Rat) / (33 * 2 ^ 304))
def q11EdgeS004G019082P05AtanH2 : Rat := ((4723921197366032323931771280617200947320307182391355112449883318219891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS004G019082P05AtanH3 : Rat := ((62495920989606943954409340172191983721700163031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G019082P05AtanH4 : Rat := ((826896694001409519545471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P05AtanP1 : Rat := ((471089664849782007225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G019082P05AtanP2 : Rat := ((221925472328279937235871104603349952200625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G019082P05AtanP3 : Rat := ((104546796380758966659869526610896547797821151680154918399515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G019082P05AtanP4 : Rat := ((49250915268130144146169857632107093620853726221552827733098461300496472280250390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G019082P05AtanP5 : Rat := ((23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G019082P05AtanP6 : Rat := ((10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G019082P05AtanH6_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 6 0 = q11EdgeS004G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P05AtanH5_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 5 1 = q11EdgeS004G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-471089664849782007225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH6)) = q11EdgeS004G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 5 0 q11EdgeS004G019082P05AtanH6 q11EdgeS004G019082P05AtanH5 q11EdgeS004G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4629af990150c604 : q11EdgeS004G019082P05AtanH4 = N3.frac (826896694001409519545471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanH4_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 4 2 = q11EdgeS004G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH4 = N3.frac (826896694001409519545471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4629af990150c604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-471089664849782007225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-471089664849782007225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH5) = N3.frac (-471089664849782007225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-471089664849782007225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826896694001409519545471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH5)) = N3.frac (826896694001409519545471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826896694001409519545471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826896694001409519545471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH5)) = q11EdgeS004G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 4 1 q11EdgeS004G019082P05AtanH5 q11EdgeS004G019082P05AtanH4 q11EdgeS004G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4d6454335a714131 : q11EdgeS004G019082P05AtanH3 = N3.frac (62495920989606943954409340172191983721700163031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanH3_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 3 3 = q11EdgeS004G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH3 = N3.frac (62495920989606943954409340172191983721700163031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d6454335a714131
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH4 = N3.frac (826896694001409519545471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4629af990150c604
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-471089664849782007225 : Int) * (826896694001409519545471 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-43282498493612973165034640512257468448669775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH4) = N3.frac (-43282498493612973165034640512257468448669775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-43282498493612973165034640512257468448669775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62495920989606943954409340172191983721700163031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH4)) = N3.frac (62495920989606943954409340172191983721700163031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62495920989606943954409340172191983721700163031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62495920989606943954409340172191983721700163031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH4)) = q11EdgeS004G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 3 2 q11EdgeS004G019082P05AtanH4 q11EdgeS004G019082P05AtanH3 q11EdgeS004G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4586deb1ca1361fc : q11EdgeS004G019082P05AtanH2 = N3.frac (4723921197366032323931771280617200947320307182391355112449883318219891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanH2_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 2 4 = q11EdgeS004G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH2 = N3.frac (4723921197366032323931771280617200947320307182391355112449883318219891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4586deb1ca1361fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH3 = N3.frac (62495920989606943954409340172191983721700163031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4d6454335a714131
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-471089664849782007225 : Int) * (62495920989606943954409340172191983721700163031 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-4205883210496055985924674939650810247966047195157128844870417128425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH3) = N3.frac (-4205883210496055985924674939650810247966047195157128844870417128425) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-4205883210496055985924674939650810247966047195157128844870417128425 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4723921197366032323931771280617200947320307182391355112449883318219891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH3)) = N3.frac (4723921197366032323931771280617200947320307182391355112449883318219891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4723921197366032323931771280617200947320307182391355112449883318219891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4723921197366032323931771280617200947320307182391355112449883318219891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH3)) = q11EdgeS004G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 2 3 q11EdgeS004G019082P05AtanH3 q11EdgeS004G019082P05AtanH2 q11EdgeS004G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d3623c9615b56c1 : q11EdgeS004G019082P05AtanH1 = N3.frac (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanH1_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 1 5 = q11EdgeS004G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH1 = N3.frac (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d3623c9615b56c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH2 = N3.frac (4723921197366032323931771280617200947320307182391355112449883318219891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4586deb1ca1361fc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-471089664849782007225 : Int) * (4723921197366032323931771280617200947320307182391355112449883318219891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-445078090728789017912917924555155781937219793760910463776961534432968192536113277580142495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH2) = N3.frac (-445078090728789017912917924555155781937219793760910463776961534432968192536113277580142495) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-445078090728789017912917924555155781937219793760910463776961534432968192536113277580142495 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH2)) = N3.frac (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH2)) = q11EdgeS004G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 1 4 q11EdgeS004G019082P05AtanH2 q11EdgeS004G019082P05AtanH1 q11EdgeS004G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_115a24a77cfd00d5 : q11EdgeS004G019082P05AtanH0 = N3.frac (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanH0_exact : hsum (-q11EdgeS004G019082P05AtanDown ^ 2) 0 6 = q11EdgeS004G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge8 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (-471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P05AtanH0 = N3.frac (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_115a24a77cfd00d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P05AtanH1 = N3.frac (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d3623c9615b56c1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-471089664849782007225 : Int) * (357183097562683184129507687386385088999246777903922048720629834483072204180738920455537510691 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-56088421906937136581226610134198832229845131974143818551433931785585720789496103754145083119735291675092625580825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH1) = N3.frac (-56088421906937136581226610134198832229845131974143818551433931785585720789496103754145083119735291675092625580825) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-56088421906937136581226610134198832229845131974143818551433931785585720789496103754145083119735291675092625580825 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH1)) = N3.frac (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P05AtanDown ^ 2)) * q11EdgeS004G019082P05AtanH1)) = q11EdgeS004G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P05AtanDown ^ 2) 0 5 q11EdgeS004G019082P05AtanH1 q11EdgeS004G019082P05AtanH0 q11EdgeS004G019082P05AtanH1_exact hBridge33
theorem q11EdgeS004G019082P05AtanP0_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84c67510618f42c9 : q11EdgeS004G019082P05AtanP1 = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP1_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP1 = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84c67510618f42c9
  have hBridge2 : q11EdgeS004G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP0 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471089664849782007225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (471089664849782007225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP0 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 0 q11EdgeS004G019082P05AtanP0 q11EdgeS004G019082P05AtanP1 q11EdgeS004G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff6022ef4ff94a6b : q11EdgeS004G019082P05AtanP2 = N3.frac (221925472328279937235871104603349952200625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP2_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP2 = N3.frac (221925472328279937235871104603349952200625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ff6022ef4ff94a6b
  have hBridge2 : q11EdgeS004G019082P05AtanP1 = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84c67510618f42c9
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471089664849782007225 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (221925472328279937235871104603349952200625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP1 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (221925472328279937235871104603349952200625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221925472328279937235871104603349952200625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (221925472328279937235871104603349952200625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP1 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 1 q11EdgeS004G019082P05AtanP1 q11EdgeS004G019082P05AtanP2 q11EdgeS004G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_424a3f1a4b528f31 : q11EdgeS004G019082P05AtanP3 = N3.frac (104546796380758966659869526610896547797821151680154918399515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP3_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP3 = N3.frac (104546796380758966659869526610896547797821151680154918399515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_424a3f1a4b528f31
  have hBridge2 : q11EdgeS004G019082P05AtanP2 = N3.frac (221925472328279937235871104603349952200625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ff6022ef4ff94a6b
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221925472328279937235871104603349952200625 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (104546796380758966659869526610896547797821151680154918399515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP2 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (104546796380758966659869526610896547797821151680154918399515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104546796380758966659869526610896547797821151680154918399515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (104546796380758966659869526610896547797821151680154918399515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP2 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 2 q11EdgeS004G019082P05AtanP2 q11EdgeS004G019082P05AtanP3 q11EdgeS004G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83adce949fc05bcd : q11EdgeS004G019082P05AtanP4 = N3.frac (49250915268130144146169857632107093620853726221552827733098461300496472280250390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP4_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP4 = N3.frac (49250915268130144146169857632107093620853726221552827733098461300496472280250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_83adce949fc05bcd
  have hBridge2 : q11EdgeS004G019082P05AtanP3 = N3.frac (104546796380758966659869526610896547797821151680154918399515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_424a3f1a4b528f31
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104546796380758966659869526610896547797821151680154918399515625 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (49250915268130144146169857632107093620853726221552827733098461300496472280250390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP3 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (49250915268130144146169857632107093620853726221552827733098461300496472280250390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49250915268130144146169857632107093620853726221552827733098461300496472280250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (49250915268130144146169857632107093620853726221552827733098461300496472280250390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP3 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 3 q11EdgeS004G019082P05AtanP3 q11EdgeS004G019082P05AtanP4 q11EdgeS004G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52b828feef29b59e : q11EdgeS004G019082P05AtanP5 = N3.frac (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP5_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP5 = N3.frac (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52b828feef29b59e
  have hBridge2 : q11EdgeS004G019082P05AtanP4 = N3.frac (49250915268130144146169857632107093620853726221552827733098461300496472280250390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_83adce949fc05bcd
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49250915268130144146169857632107093620853726221552827733098461300496472280250390625 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP4 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP4 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 4 q11EdgeS004G019082P05AtanP4 q11EdgeS004G019082P05AtanP5 q11EdgeS004G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_874315bd00cd4a30 : q11EdgeS004G019082P05AtanP6 = N3.frac (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanP6_exact : (q11EdgeS004G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P05AtanP6 = N3.frac (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_874315bd00cd4a30
  have hBridge2 : q11EdgeS004G019082P05AtanP5 = N3.frac (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_52b828feef29b59e
  have hBridge3 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21704600085 : Int) * (-21704600085 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (471089664849782007225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P05AtanDown ^ 2) = (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanDown) := pow_two q11EdgeS004G019082P05AtanDown
  have hBridge10 : (q11EdgeS004G019082P05AtanDown ^ 2) = N3.frac (471089664849782007225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23201597167208441148310758083897971760268976902149383761707012820374943172183346458742749670902822265625 : Int) * (471089664849782007225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P05AtanP5 * (q11EdgeS004G019082P05AtanDown ^ 2)) = N3.frac (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P05AtanP5 * (q11EdgeS004G019082P05AtanDown ^ 2)) = q11EdgeS004G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P05AtanDown ^ 2) 5 q11EdgeS004G019082P05AtanP5 q11EdgeS004G019082P05AtanP6 q11EdgeS004G019082P05AtanP5_exact hBridge19
def q11EdgeS004G019082P05AtanSeries : QI := ⟨((-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455 : Rat) / (143 * 2 ^ 494)), ((-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993 : Rat) / (143 * 2 ^ 494))⟩
def q11EdgeS004G019082P05AtanShifted : QI := ⟨((1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037 : Rat) / (68187713623046875 * 2 ^ 494)), ((1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS004G019082P05AtanPositive : QI := ⟨((3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Rat) / (68187713623046875 * 2 ^ 494)), ((3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS004G019082P05AtanValue : QI := ⟨((553105257269 : Rat) / 549755813888), ((276552628635 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_345bd436a948428c : q11EdgeS004G019082P05AtanSeries.lo = N3.frac (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7650e28597c6fc6a : q11EdgeS004G019082P05AtanSeries.hi = N3.frac (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993) (((143 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanSeries_exact : atser q11EdgeS004G019082P05AtanRatio = q11EdgeS004G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P05AtanRatio q11EdgeS004G019082P05AtanDown q11EdgeS004G019082P05AtanUp q11EdgeS004G019082P05AtanH0 q11EdgeS004G019082P05AtanP6 q11EdgeS004G019082P05AtanSeries
    q11EdgeS004G019082P05AtanDown_exact q11EdgeS004G019082P05AtanUp_exact q11EdgeS004G019082P05AtanH0_exact q11EdgeS004G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05AtanDown = N3.frac (-21704600085) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G019082P05AtanUp = N3.frac (-86818400339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P05AtanH0 = N3.frac (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_115a24a77cfd00d5
  have hBridge7 : q11EdgeS004G019082P05AtanP6 = N3.frac (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_874315bd00cd4a30
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21704600085 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21704600084 rfl
  have hBridge11 : q11EdgeS004G019082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (-21704600085 : Int) * (27032790838114267321860613458714535658762475616470850765663017783633347997114836191593162967113644211379464117755111 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (-586735914322722147753768593234167654649911559260063654928431850868004876547013253358814041221433654354966474857482032219784435 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) = N3.frac (-586735914322722147753768593234167654649911559260063654928431850868004876547013253358814041221433654354966474857482032219784435) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082P05AtanDown) = N3.frac (21704600085) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21704600085) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21704600085 : Int) * (10930032633479876170097752262303579249422814273005051771915278485814330779859974415597984744329730583020508482800234619140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) = N3.frac (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat)) = N3.frac (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt33 : ((-586735914322722147753768593234167654649911559260063654928431850868004876547013253358814041221433654354966474857482032219784435 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) - (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat))) = N3.frac (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt38 : ((-586735914322722147753768593234167654649911559260063654928431850868004876547013253358814041221433654354966474857482032219784435 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (237231987225680094167293148210703208472826650870804659894141754036004395138766916988885845007607773680254027972529193352619552001953125 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (-576322659347445157726456526497301524476438685138952115484897556836071417637213579227323109227222730694512571448406935768859710180894113325570939841705 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) + (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat))) = N3.frac (-576322659347445157726456526497301524476438685138952115484897556836071417637213579227323109227222730694512571448406935768859710180894113325570939841705) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86818400339 : Int) * 274877906944 - (-21704600085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G019082P05AtanUp - q11EdgeS004G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt48 : ((-576322659347445157726456526497301524476438685138952115484897556836071417637213579227323109227222730694512571448406935768859710180894113325570939841705 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 494 : Nat) : Int)) * (((143 * 2 ^ 494 : Nat) : Int) : Int) = (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993 : Int) * ((143 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) + (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P05AtanUp - q11EdgeS004G019082P05AtanDown)) = N3.frac (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993) (((143 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082P05AtanSeries.lo = N3.frac (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_345bd436a948428c
  have hBridge53 : q11EdgeS004G019082P05AtanSeries.hi = N3.frac (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7650e28597c6fc6a
  have hInt54 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt56 : (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) - (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat))) = q11EdgeS004G019082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt60 : (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993 : Int) * ((143 * 2 ^ 494 : Nat) : Int) = (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993 : Int) * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082P05AtanDown * q11EdgeS004G019082P05AtanH0) + (((-q11EdgeS004G019082P05AtanDown) * q11EdgeS004G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P05AtanUp - q11EdgeS004G019082P05AtanDown)) = q11EdgeS004G019082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fd454f2ab7b029cd : q11EdgeS004G019082P05AtanShifted.lo = N3.frac (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55410a79b764010e : q11EdgeS004G019082P05AtanShifted.hi = N3.frac (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanShifted_exact : atanS q11EdgeS004G019082P05AtanReduced = q11EdgeS004G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P05AtanReduced q11EdgeS004G019082P05AtanRatio q11EdgeS004G019082P05AtanIndex q11EdgeS004G019082P05AtanSeries q11EdgeS004G019082P05AtanShifted
    q11EdgeS004G019082P05AtanIndex_exact q11EdgeS004G019082P05AtanRatio_exact q11EdgeS004G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P05AtanSeries.lo = N3.frac (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_345bd436a948428c
  have hBridge9 : q11EdgeS004G019082P05AtanSeries.hi = N3.frac (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993) (((143 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7650e28597c6fc6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (-576322659347450376830175491459373204925699320609538517671216714538589088755802371324016162099396486183102738819427901357475105823147870955714982810455 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G019082P05AtanSeries.lo) = N3.frac (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((143 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((143 * 2 ^ 494 : Nat) : Int) + (-576322659340793129721703132234994112986647667640547589751887221948375219334312368462509291432941430198380207296394837171119162120446404651465858509993 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843 : Int) * 1000000000000000000000 * ((143 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G019082P05AtanSeries.hi) = N3.frac (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P05AtanShifted.lo = N3.frac (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd454f2ab7b029cd
  have hBridge21 : q11EdgeS004G019082P05AtanShifted.hi = N3.frac (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55410a79b764010e
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G019082P05AtanSeries.lo) = q11EdgeS004G019082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G019082P05AtanSeries.hi) = q11EdgeS004G019082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20f23f58ef2db45f : q11EdgeS004G019082P05AtanPositive.lo = N3.frac (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a0a638ff373bb2e : q11EdgeS004G019082P05AtanPositive.hi = N3.frac (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P05AtanPositive_exact : atanP q11EdgeS004G019082P05AtanMagnitude = q11EdgeS004G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P05AtanMagnitude q11EdgeS004G019082P05AtanReduced q11EdgeS004G019082P05AtanShifted q11EdgeS004G019082P05AtanPositive
    q11EdgeS004G019082P05AtanReduced_exact q11EdgeS004G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05AtanMagnitude = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt7 : (1 : Int) * 87528896395000000000 < (138162458270683939237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50633561875683939236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P05AtanShifted.lo = N3.frac (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd454f2ab7b029cd
  have hBridge24 : q11EdgeS004G019082P05AtanShifted.hi = N3.frac (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55410a79b764010e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (1969448545996323091449883499743852604760498228582459253922013849197532106105625615120143092787440418601434180425205660030240354324978009141955182895886381074113995843 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P05AtanShifted.hi) = N3.frac (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (1969448545993148668653735990472279998707211497960243937733648126464110140358511561388178662160668133763096359353784153011440593440908097500877023512085534652346031037 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P05AtanShifted.lo) = N3.frac (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P05AtanPositive.lo = N3.frac (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20f23f58ef2db45f
  have hBridge46 : q11EdgeS004G019082P05AtanPositive.hi = N3.frac (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0a638ff373bb2e
  have hInt47 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P05AtanShifted.hi) = q11EdgeS004G019082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P05AtanShifted.lo) = q11EdgeS004G019082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P05AtanValue_exact : atanI q11EdgeS004G019082P05AtanArgument = q11EdgeS004G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P05AtanArgument q11EdgeS004G019082P05AtanMagnitude q11EdgeS004G019082P05AtanPositive q11EdgeS004G019082P05AtanValue
    q11EdgeS004G019082P05AtanMagnitude_exact q11EdgeS004G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05AtanArgument = N3.frac (138162458270683939237) (87528896395000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87528896395000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87528896394999999999 rfl
  have hInt7 : (0 : Int) * 87528896395000000000 ≤ (138162458270683939237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138162458270683939237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P05AtanPositive.lo = N3.frac (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_20f23f58ef2db45f
  have hBridge10 : q11EdgeS004G019082P05AtanPositive.hi = N3.frac (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0a638ff373bb2e
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1106210514538 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) ≤ (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2906456309710438113516747788436994341394496140061718818785270202449111439660738941872161355948258040346053603396406207892287825728956767128009401055159306560011763712 rfl
  have hInt13 : (3508826886112681103791100536087127285752882332484521750868588923443417370744005487335987100481028829776340457890274505605123383289340505344932861509337200485838511037 : Int) * 1099511627776 < ((1106210514538 : Int)+1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 581122148845709457479880366722558640809015847446803638815194213382358549801967961855993118567986896184065546215790253623720459600248114112611654944840693439988236287 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P05AtanPositive.lo) = N3.frac (1106210514538) 1099511627776 := root129_rdn_cert (1106210514538 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1106210514540 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2909192646168845223332881610687981287918531724277209120459401994045423507878293321724601885742236006618299891836489427026235969386958430033309715083239448254452072447 rfl
  have hInt17 : (3508826886115855526604685937651480629661152203882534831967972206114381948779121863147108881055114649133319051334277237306573739921471399293591062319784071313809581123 : Int) * 1099511627776 ≤ (1106210514540 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 578385812387302347663746544471571694284980263231313337141062421786046481584413582003552588774008929911819257775707034489772315942246451207311340916760551745547927552 rfl
  have hBridge18 : (rup q11EdgeS004G019082P05AtanPositive.hi) = N3.frac (1106210514540) 1099511627776 := root129_rup_cert (1106210514540 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P05AtanValue.lo = N3.frac (553105257269) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082P05AtanValue.hi = N3.frac (276552628635) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1106210514538 : Int) * 549755813888 = (553105257269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P05AtanPositive.lo) = q11EdgeS004G019082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1106210514540 : Int) * 274877906944 = (276552628635 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P05AtanPositive.hi) = q11EdgeS004G019082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P05 : EV := ⟨⟨((-2319650115 : Rat) / 274877906944), ((-9278600457 : Rat) / 1099511627776)⟩, ⟨((391006571933 : Rat) / 1099511627776), ((195503285967 : Rat) / 549755813888)⟩, ⟨((553105257269 : Rat) / 549755813888), ((276552628635 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G019082P05AtU_exact : edge q11EdgeS004G019082P05U q11EdgeS004G019082Y = q11EdgeS004G019082P05 := by
  refine q11Edge082_exact q11EdgeS004G019082P05U q11EdgeS004G019082Y q11EdgeS004G019082P05LogArgument q11EdgeS004G019082P05AtanArgument q11EdgeS004G019082P05LogValue q11EdgeS004G019082P05AtanValue q11EdgeS004G019082P05
    q11EdgeS004G019082P05LogArgument_exact q11EdgeS004G019082P05AtanArgument_exact q11EdgeS004G019082P05LogValue_exact q11EdgeS004G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P05U = N3.frac (138162458270683939237) (114609385221728502500) := rfl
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
  have hInt18 : (0 : Int) * 114609385221728502500 ≤ (138162458270683939237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138162458270683939237 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P05LogValue.lo = N3.frac (391006571933) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G019082P05LogValue.hi = N3.frac (195503285967) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (391006571933 : Int) * (1099511627776 : Int) = (391006571933 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) = N3.frac (391006571933) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (195503285967 : Int) * (549755813888 : Int) = (195503285967 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) = N3.frac (195503285967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P05AtanValue.lo = N3.frac (553105257269) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082P05AtanValue.hi = N3.frac (276552628635) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((391006571933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-708505055843 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-708505055843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138162458270683939237 : Int) * (-708505055843 : Int) * (126014351703549344468109885440000 : Int) = (-97888800212477081578913903811791 : Int) * 114609385221728502500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (-97888800212477081578913903811791) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (553105257269 : Int) * (196897424536795850731421696 : Int) = (151289664871962880141421875 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.lo) = N3.frac (151289664871962880141421875) (196897424536795850731421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-97888800212477081578913903811791 : Int) * 196897424536795850731421696 + (151289664871962880141421875 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (-1063414694420838288403903811791 : Int) * 126014351703549344468109885440000 * 196897424536795850731421696 := rfl
  have hBridge57 : ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.lo)) = N3.frac (-1063414694420838288403903811791) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((195503285967 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-354252527921 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-354252527921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (114609385221728502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (138162458270683939237 : Int) * (-354252527921 : Int) * (63007175851774672234054942720000 : Int) = (-48944400106169459560321609936277 : Int) * 114609385221728502500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48944400106169459560321609936277) (63007175851774672234054942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (871227542198211728900096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (276552628635 : Int) * (871227542198211728900096 : Int) = (669423295894851362578125 : Int) * 45843754088691401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.hi) = N3.frac (669423295894851362578125) (871227542198211728900096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871227542198211728900096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48944400106169459560321609936277 : Int) * 871227542198211728900096 + (669423295894851362578125 : Int) * 63007175851774672234054942720000) * (63007175851774672234054942720000 : Int) = (-531707347053809018671609936277 : Int) * 63007175851774672234054942720000 * 871227542198211728900096 := rfl
  have hBridge77 : ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.hi)) = N3.frac (-531707347053809018671609936277) (63007175851774672234054942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-9278600460 : Int) * 126014351703549344468109885440000 ≤ (-1063414694420838288403903811791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19581199157060813318877750493184 rfl
  have hInt80 : (-1063414694420838288403903811791 : Int) * 1099511627776 < ((-9278600460 : Int)+1) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106433152546488531149232134946815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.lo))) = N3.frac (-9278600460) 1099511627776 := root129_rdn_cert (-9278600460 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (63007175851774672234054942720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-9278600457 : Int)-1) * 63007175851774672234054942720000 < (-531707347053809018671609936277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55970901923051056484495862530047 rfl
  have hInt84 : (-531707347053809018671609936277 : Int) * 1099511627776 ≤ (-9278600457 : Int) * 63007175851774672234054942720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7036273928723615749559080189952 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.hi))) = N3.frac (-9278600457) 1099511627776 := root129_rup_cert (-9278600457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P05.g.lo = N3.frac (-2319650115) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-9278600460 : Int) * 274877906944 = (-2319650115 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.lo))) = q11EdgeS004G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P05.g.hi = N3.frac (-9278600457) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-9278600457 : Int) * 1099511627776 = (-9278600457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P05AtanValue.hi))) = q11EdgeS004G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P05.l.lo = N3.frac (391006571933) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (391006571933 : Int) * 1099511627776 = (391006571933 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.lo) = q11EdgeS004G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P05.l.hi = N3.frac (195503285967) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (195503285967 : Int) * 549755813888 = (195503285967 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P05LogValue.hi) = q11EdgeS004G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P05.a.lo = N3.frac (553105257269) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (553105257269 : Int) * 549755813888 = (553105257269 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082P05AtanValue.lo = q11EdgeS004G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P05.a.hi = N3.frac (276552628635) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (276552628635 : Int) * 274877906944 = (276552628635 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G019082P05AtanValue.hi = q11EdgeS004G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P05_exact : edge (q11EdgeS004G019082X - pinnedEdge 5) q11EdgeS004G019082Y = q11EdgeS004G019082P05 := by
  rw [q11EdgeS004G019082P05U_exact]
  exact q11EdgeS004G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
