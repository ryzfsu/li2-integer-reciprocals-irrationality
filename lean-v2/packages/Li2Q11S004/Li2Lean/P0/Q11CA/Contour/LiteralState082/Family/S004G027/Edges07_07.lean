/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082P07U : Rat := ((628189263521634782747 : Rat) / 760418551190687905625)
def q11EdgeS004G027082P07LogArgument : Rat := ((838464515990782937410147999993509888866009 : Rat) / 578236372994944842813536376101648906640625)
def q11EdgeS004G027082P07AtanArgument : Rat := ((628189263521634782747 : Rat) / 666215254393750000000)
theorem q11EdgeS004G027082P07U_exact : q11EdgeS004G027082X - pinnedEdge 7 = q11EdgeS004G027082P07U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 32 - (36 : Int) * 6083348409525503245000) * (760418551190687905625 : Int) = (628189263521634782747 : Int) * 6083348409525503245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G027082X - pinnedEdge 7) = N3.frac (628189263521634782747) (760418551190687905625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082P07U = N3.frac (628189263521634782747) (760418551190687905625) := rfl
  have hInt9 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (628189263521634782747 : Int) * 760418551190687905625 = (628189263521634782747 : Int) * 760418551190687905625 := rfl
  have hBridge12 : (q11EdgeS004G027082X - pinnedEdge 7) = q11EdgeS004G027082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082P07LogArgument_exact : q11EdgeS004G027082P07U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082P07LogArgument := by
  have hBridge1 : q11EdgeS004G027082P07U = N3.frac (628189263521634782747) (760418551190687905625) := rfl
  have hInt2 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628189263521634782747 : Int) * (628189263521634782747 : Int) * (578236372994944842813536376101648906640625 : Int) = (394621750803853908730108937493509888866009 : Int) * 760418551190687905625 * 760418551190687905625 := rfl
  have hBridge6 : (q11EdgeS004G027082P07U * q11EdgeS004G027082P07U) = N3.frac (394621750803853908730108937493509888866009) (578236372994944842813536376101648906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07U ^ 2) = (q11EdgeS004G027082P07U * q11EdgeS004G027082P07U) := pow_two q11EdgeS004G027082P07U
  have hBridge8 : (q11EdgeS004G027082P07U ^ 2) = N3.frac (394621750803853908730108937493509888866009) (578236372994944842813536376101648906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((394621750803853908730108937493509888866009 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 578236372994944842813536376101648906640625) * (578236372994944842813536376101648906640625 : Int) = (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082P07U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082P07LogArgument = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := rfl
  have hInt23 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 = (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 := rfl
  have hBridge26 : ((q11EdgeS004G027082P07U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082P07AtanArgument_exact : q11EdgeS004G027082P07U / q11EdgeS004G027082Y = q11EdgeS004G027082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G027082P07U = N3.frac (628189263521634782747) (760418551190687905625) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (628189263521634782747 : Int) * 1216669681905100649 * (666215254393750000000 : Int) = (628189263521634782747 : Int) * 760418551190687905625 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082P07U / q11EdgeS004G027082Y) = N3.frac (628189263521634782747) (666215254393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082P07AtanArgument = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hInt10 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628189263521634782747 : Int) * 666215254393750000000 = (628189263521634782747 : Int) * 666215254393750000000 := rfl
  have hBridge13 : (q11EdgeS004G027082P07U / q11EdgeS004G027082Y) = q11EdgeS004G027082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082P07LogK : Int := 1
def q11EdgeS004G027082P07LogDown : Rat := ((12455728637 : Rat) / 17179869184)
def q11EdgeS004G027082P07LogUp : Rat := ((797166632769 : Rat) / 1099511627776)
def q11EdgeS004G027082P07LogY : Rat := ((-4724140547 : Rat) / 29635597821)
theorem q11EdgeS004G027082P07LogK_exact : logRed q11EdgeS004G027082P07LogArgument = q11EdgeS004G027082P07LogK := by
  have hBridge1 : q11EdgeS004G027082P07LogArgument = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := rfl
  have hInt2 : (578236372994944842813536376101648906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-286295584894799356156534261417240432800236 : Int) * 838464515990782937410147999993509888866009 + (415139379378361318631152660506109310397917 : Int) * 578236372994944842813536376101648906640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082P07LogArgument.num = (838464515990782937410147999993509888866009 : Int) ∧ q11EdgeS004G027082P07LogArgument.den = (578236372994944842813536376101648906640625 : Nat) := N3.canonical hInt2 (-286295584894799356156534261417240432800236) (415139379378361318631152660506109310397917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 838464515990782937410147999993509888866009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (838464515990782937410147999993509888866009 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 838464515990782937410147999993509888866009 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 578236372994944842813536376101648906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (578236372994944842813536376101648906640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 578236372994944842813536376101648906640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1156472745989889685627072752203297813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (838464515990782937410147999993509888866009 : Int) * 1 * (1156472745989889685627072752203297813281250 : Int) = (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082P07LogArgument / pow2z (1 : Int)) = N3.frac (838464515990782937410147999993509888866009) (1156472745989889685627072752203297813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1156472745989889685627072752203297813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156472745989889685627072752203297813281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (838464515990782937410147999993509888866009 : Int) * 3 ≤ (4 : Int) * 1156472745989889685627072752203297813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2110497435987209930277847008832661586526973 rfl
  have hBridge42 : (q11EdgeS004G027082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1156472745989889685627072752203297813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156472745989889685627072752203297813281249 rfl
  have hInt45 : (2 : Int) * 1156472745989889685627072752203297813281250 ≤ (838464515990782937410147999993509888866009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202448055992569440976298495573934040035527 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G027082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 838464515990782937410147999993509888866009 : Int) - (Nat.log2 578236372994944842813536376101648906640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G027082P07LogDown_exact : rdn (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK) = q11EdgeS004G027082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogArgument = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := rfl
  have hInt10 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156472745989889685627072752203297813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838464515990782937410147999993509888866009 : Int) * 1 * (1156472745989889685627072752203297813281250 : Int) = (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK) = N3.frac (838464515990782937410147999993509888866009) (1156472745989889685627072752203297813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1156472745989889685627072752203297813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (797166632768 : Int) * 1156472745989889685627072752203297813281250 ≤ (838464515990782937410147999993509888866009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718793261410880759469524544106762496665984 rfl
  have hInt18 : (838464515990782937410147999993509888866009 : Int) * 1099511627776 < ((797166632768 : Int)+1) * 1156472745989889685627072752203297813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437679484579008926157548208096535316615265 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK)) = N3.frac (797166632768) 1099511627776 := root129_rdn_cert (797166632768 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P07LogDown = N3.frac (12455728637) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797166632768 : Int) * 17179869184 = (12455728637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK)) = q11EdgeS004G027082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P07LogUp_exact : rup (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK) = q11EdgeS004G027082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G027082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G027082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogArgument = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := rfl
  have hInt10 : (578236372994944842813536376101648906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1156472745989889685627072752203297813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838464515990782937410147999993509888866009 : Int) * 1 * (1156472745989889685627072752203297813281250 : Int) = (838464515990782937410147999993509888866009 : Int) * 578236372994944842813536376101648906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK) = N3.frac (838464515990782937410147999993509888866009) (1156472745989889685627072752203297813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1156472745989889685627072752203297813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((797166632769 : Int)-1) * 1156472745989889685627072752203297813281250 < (838464515990782937410147999993509888866009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718793261410880759469524544106762496665983 rfl
  have hInt18 : (838464515990782937410147999993509888866009 : Int) * 1099511627776 ≤ (797166632769 : Int) * 1156472745989889685627072752203297813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 437679484579008926157548208096535316615266 rfl
  have hBridge19 : (rup (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK)) = N3.frac (797166632769) 1099511627776 := root129_rup_cert (797166632769 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082P07LogUp = N3.frac (797166632769) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (797166632769 : Int) * 1099511627776 = (797166632769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082P07LogArgument / pow2z q11EdgeS004G027082P07LogK)) = q11EdgeS004G027082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082P07LogY_exact : logCoordinate q11EdgeS004G027082P07LogDown = q11EdgeS004G027082P07LogY := by
  have hBridge1 : q11EdgeS004G027082P07LogDown = N3.frac (12455728637) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12455728637 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-4724140547 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082P07LogDown - (1 : Rat)) = N3.frac (-4724140547) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((12455728637 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (29635597821 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082P07LogDown + (1 : Rat)) = N3.frac (29635597821) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4724140547 : Int) * 17179869184 * (29635597821 : Int) = (-4724140547 : Int) * 17179869184 * (29635597821 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082P07LogDown - (1 : Rat)) / (q11EdgeS004G027082P07LogDown + (1 : Rat))) = N3.frac (-4724140547) (29635597821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082P07LogDown = ((q11EdgeS004G027082P07LogDown - (1 : Rat)) / (q11EdgeS004G027082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082P07LogDown = N3.frac (-4724140547) (29635597821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt23 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4724140547 : Int) * 29635597821 = (-4724140547 : Int) * 29635597821 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082P07LogDown = q11EdgeS004G027082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082P07LogH0 : Rat := ((9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452 : Rat) / 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685)
def q11EdgeS004G027082P07LogH1 : Rat := ((3692512381077804171145087797061300881316657782390057328832316285984983759103396078463 : Rat) / 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285)
def q11EdgeS004G027082P07LogH2 : Rat := ((2530007225514059988152016045814201727504902267469571955656259552 : Rat) / 12420057009734153000794075956117317480080185492105689933346936885)
def q11EdgeS004G027082P07LogH3 : Rat := ((2885365373301805494682570158316760774925005 : Rat) / 19798133123758374686386381191660472906600479)
def q11EdgeS004G027082P07LogH4 : Rat := ((365252325016997946716 : Rat) / 3220318413429553142817)
def q11EdgeS004G027082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P07LogP1 : Rat := ((22317503907809459209 : Rat) / 878268658208059948041)
def q11EdgeS004G027082P07LogP2 : Rat := ((498070980675090482768484483337034905681 : Rat) / 771355835990586026742326539934823619737681)
def q11EdgeS004G027082P07LogP3 : Rat := ((11115701057582821488807281661528358485341863950824931866329 : Rat) / 677457655076408345497858688515490044368010117751219450909832921)
def q11EdgeS004G027082P07LogP4 : Rat := ((248074701790646357138091519385526736655094601743811136088026623493400566073761 : Rat) / 594989825716735849575579912485322708488745966302646454795956849251578405719251257761)
def q11EdgeS004G027082P07LogP5 : Rat := ((5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049 : Rat) / 522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201)
def q11EdgeS004G027082P07LogP6 : Rat := ((123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241 : Rat) / 458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241)
theorem q11EdgeS004G027082P07LogH6_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 6 0 = q11EdgeS004G027082P07LogH6 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082P07LogH5_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 5 1 = q11EdgeS004G027082P07LogH5 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 878268658208059948041 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH6)) = q11EdgeS004G027082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 5 0 q11EdgeS004G027082P07LogH6 q11EdgeS004G027082P07LogH5 q11EdgeS004G027082P07LogH6_exact hBridge32
theorem q11EdgeS004G027082P07LogH4_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 4 2 = q11EdgeS004G027082P07LogH4 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH4 = N3.frac (365252325016997946716) (3220318413429553142817) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9660955240288659428451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (1 : Int) * (9660955240288659428451 : Int) = (22317503907809459209 : Int) * 878268658208059948041 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH5) = N3.frac (22317503907809459209) (9660955240288659428451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9660955240288659428451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3220318413429553142817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9660955240288659428451 + (22317503907809459209 : Int) * 9) * (3220318413429553142817 : Int) = (365252325016997946716 : Int) * 9 * 9660955240288659428451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH5)) = N3.frac (365252325016997946716) (3220318413429553142817) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3220318413429553142817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3220318413429553142817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365252325016997946716 : Int) * 3220318413429553142817 = (365252325016997946716 : Int) * 3220318413429553142817 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH5)) = q11EdgeS004G027082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 4 1 q11EdgeS004G027082P07LogH5 q11EdgeS004G027082P07LogH4 q11EdgeS004G027082P07LogH5_exact hBridge32
theorem q11EdgeS004G027082P07LogH3_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 3 3 = q11EdgeS004G027082P07LogH3 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH3 = N3.frac (2885365373301805494682570158316760774925005) (19798133123758374686386381191660472906600479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH4 = N3.frac (365252325016997946716) (3220318413429553142817) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3220318413429553142817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2828304731965482098055197313094353272371497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (365252325016997946716 : Int) * (2828304731965482098055197313094353272371497 : Int) = (8151520190903342375338977888915357507644 : Int) * 878268658208059948041 * 3220318413429553142817 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH4) = N3.frac (8151520190903342375338977888915357507644) (2828304731965482098055197313094353272371497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2828304731965482098055197313094353272371497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19798133123758374686386381191660472906600479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2828304731965482098055197313094353272371497 + (8151520190903342375338977888915357507644 : Int) * 7) * (19798133123758374686386381191660472906600479 : Int) = (2885365373301805494682570158316760774925005 : Int) * 7 * 2828304731965482098055197313094353272371497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH4)) = N3.frac (2885365373301805494682570158316760774925005) (19798133123758374686386381191660472906600479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19798133123758374686386381191660472906600479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19798133123758374686386381191660472906600479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2885365373301805494682570158316760774925005 : Int) * 19798133123758374686386381191660472906600479 = (2885365373301805494682570158316760774925005 : Int) * 19798133123758374686386381191660472906600479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH4)) = q11EdgeS004G027082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 3 2 q11EdgeS004G027082P07LogH4 q11EdgeS004G027082P07LogH3 q11EdgeS004G027082P07LogH4_exact hBridge32
theorem q11EdgeS004G027082P07LogH2_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 2 4 = q11EdgeS004G027082P07LogH2 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH2 = N3.frac (2530007225514059988152016045814201727504902267469571955656259552) (12420057009734153000794075956117317480080185492105689933346936885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH3 = N3.frac (2885365373301805494682570158316760774925005) (19798133123758374686386381191660472906600479) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19798133123758374686386381191660472906600479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2484011401946830600158815191223463496016037098421137986669387377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (2885365373301805494682570158316760774925005 : Int) * (2484011401946830600158815191223463496016037098421137986669387377 : Int) = (9199164713445877598640170918147646297773033809686793797374435 : Int) * 878268658208059948041 * 19798133123758374686386381191660472906600479 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH3) = N3.frac (9199164713445877598640170918147646297773033809686793797374435) (2484011401946830600158815191223463496016037098421137986669387377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2484011401946830600158815191223463496016037098421137986669387377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12420057009734153000794075956117317480080185492105689933346936885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2484011401946830600158815191223463496016037098421137986669387377 + (9199164713445877598640170918147646297773033809686793797374435 : Int) * 5) * (12420057009734153000794075956117317480080185492105689933346936885 : Int) = (2530007225514059988152016045814201727504902267469571955656259552 : Int) * 5 * 2484011401946830600158815191223463496016037098421137986669387377 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH3)) = N3.frac (2530007225514059988152016045814201727504902267469571955656259552) (12420057009734153000794075956117317480080185492105689933346936885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12420057009734153000794075956117317480080185492105689933346936885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12420057009734153000794075956117317480080185492105689933346936885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2530007225514059988152016045814201727504902267469571955656259552 : Int) * 12420057009734153000794075956117317480080185492105689933346936885 = (2530007225514059988152016045814201727504902267469571955656259552 : Int) * 12420057009734153000794075956117317480080185492105689933346936885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH3)) = q11EdgeS004G027082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 2 3 q11EdgeS004G027082P07LogH3 q11EdgeS004G027082P07LogH2 q11EdgeS004G027082P07LogH3_exact hBridge32
theorem q11EdgeS004G027082P07LogH1_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 1 5 = q11EdgeS004G027082P07LogH1 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH1 = N3.frac (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463) (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH2 = N3.frac (2530007225514059988152016045814201727504902267469571955656259552) (12420057009734153000794075956117317480080185492105689933346936885) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12420057009734153000794075956117317480080185492105689933346936885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (2530007225514059988152016045814201727504902267469571955656259552 : Int) * (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) = (56463446142196201516543887428773218329876877207217882857024429447560168596860614368 : Int) * 878268658208059948041 * 12420057009734153000794075956117317480080185492105689933346936885 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH2) = N3.frac (56463446142196201516543887428773218329876877207217882857024429447560168596860614368) (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 + (56463446142196201516543887428773218329876877207217882857024429447560168596860614368 : Int) * 3) * (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) = (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463 : Int) * 3 * 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH2)) = N3.frac (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463) (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463 : Int) * 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 = (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463 : Int) * 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH2)) = q11EdgeS004G027082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 1 4 q11EdgeS004G027082P07LogH2 q11EdgeS004G027082P07LogH1 q11EdgeS004G027082P07LogH2_exact hBridge32
theorem q11EdgeS004G027082P07LogH0_exact : hsum (q11EdgeS004G027082P07LogY ^ 2) 0 6 = q11EdgeS004G027082P07LogH0 := by
  have hBridge1 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt2 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge6 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge8 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082P07LogH0 = N3.frac (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452) (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082P07LogH1 = N3.frac (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463) (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285) := rfl
  have hInt19 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22317503907809459209 : Int) * (3692512381077804171145087797061300881316657782390057328832316285984983759103396078463 : Int) * (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) = (82407659494338705611721339506605608929731846498573644921226352395190864021612811537588162593827361915767 : Int) * 878268658208059948041 * 10908146804806823908885631728897582988960342715548518337925875569612270771519606392285 := rfl
  have hBridge23 : ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH1) = N3.frac (82407659494338705611721339506605608929731846498573644921226352395190864021612811537588162593827361915767) (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 + (82407659494338705611721339506605608929731846498573644921226352395190864021612811537588162593827361915767 : Int) * 1) * (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) = (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452 : Int) * 1 * 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH1)) = N3.frac (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452) (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452 : Int) * 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 = (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452 : Int) * 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082P07LogY ^ 2) * q11EdgeS004G027082P07LogH1)) = q11EdgeS004G027082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 0 5 q11EdgeS004G027082P07LogH1 q11EdgeS004G027082P07LogH0 q11EdgeS004G027082P07LogH1_exact hBridge32
theorem q11EdgeS004G027082P07LogP0_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P07LogP0 := by
  have hBridge1 : q11EdgeS004G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082P07LogP1_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P07LogP1 := by
  have hBridge1 : q11EdgeS004G027082P07LogP1 = N3.frac (22317503907809459209) (878268658208059948041) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22317503907809459209 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 1 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP0 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22317503907809459209 : Int) * 878268658208059948041 = (22317503907809459209 : Int) * 878268658208059948041 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP0 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 0 q11EdgeS004G027082P07LogP0 q11EdgeS004G027082P07LogP1 q11EdgeS004G027082P07LogP0_exact hBridge19
theorem q11EdgeS004G027082P07LogP2_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P07LogP2 := by
  have hBridge1 : q11EdgeS004G027082P07LogP2 = N3.frac (498070980675090482768484483337034905681) (771355835990586026742326539934823619737681) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP1 = N3.frac (22317503907809459209) (878268658208059948041) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771355835990586026742326539934823619737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22317503907809459209 : Int) * (22317503907809459209 : Int) * (771355835990586026742326539934823619737681 : Int) = (498070980675090482768484483337034905681 : Int) * 878268658208059948041 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP1 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (498070980675090482768484483337034905681) (771355835990586026742326539934823619737681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771355835990586026742326539934823619737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771355835990586026742326539934823619737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (498070980675090482768484483337034905681 : Int) * 771355835990586026742326539934823619737681 = (498070980675090482768484483337034905681 : Int) * 771355835990586026742326539934823619737681 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP1 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 1 q11EdgeS004G027082P07LogP1 q11EdgeS004G027082P07LogP2 q11EdgeS004G027082P07LogP1_exact hBridge19
theorem q11EdgeS004G027082P07LogP3_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P07LogP3 := by
  have hBridge1 : q11EdgeS004G027082P07LogP3 = N3.frac (11115701057582821488807281661528358485341863950824931866329) (677457655076408345497858688515490044368010117751219450909832921) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP2 = N3.frac (498070980675090482768484483337034905681) (771355835990586026742326539934823619737681) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (771355835990586026742326539934823619737681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677457655076408345497858688515490044368010117751219450909832921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498070980675090482768484483337034905681 : Int) * (22317503907809459209 : Int) * (677457655076408345497858688515490044368010117751219450909832921 : Int) = (11115701057582821488807281661528358485341863950824931866329 : Int) * 771355835990586026742326539934823619737681 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP2 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (11115701057582821488807281661528358485341863950824931866329) (677457655076408345497858688515490044368010117751219450909832921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677457655076408345497858688515490044368010117751219450909832921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677457655076408345497858688515490044368010117751219450909832921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11115701057582821488807281661528358485341863950824931866329 : Int) * 677457655076408345497858688515490044368010117751219450909832921 = (11115701057582821488807281661528358485341863950824931866329 : Int) * 677457655076408345497858688515490044368010117751219450909832921 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP2 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 2 q11EdgeS004G027082P07LogP2 q11EdgeS004G027082P07LogP3 q11EdgeS004G027082P07LogP2_exact hBridge19
theorem q11EdgeS004G027082P07LogP4_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P07LogP4 := by
  have hBridge1 : q11EdgeS004G027082P07LogP4 = N3.frac (248074701790646357138091519385526736655094601743811136088026623493400566073761) (594989825716735849575579912485322708488745966302646454795956849251578405719251257761) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP3 = N3.frac (11115701057582821488807281661528358485341863950824931866329) (677457655076408345497858688515490044368010117751219450909832921) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (677457655076408345497858688515490044368010117751219450909832921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594989825716735849575579912485322708488745966302646454795956849251578405719251257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11115701057582821488807281661528358485341863950824931866329 : Int) * (22317503907809459209 : Int) * (594989825716735849575579912485322708488745966302646454795956849251578405719251257761 : Int) = (248074701790646357138091519385526736655094601743811136088026623493400566073761 : Int) * 677457655076408345497858688515490044368010117751219450909832921 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP3 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (248074701790646357138091519385526736655094601743811136088026623493400566073761) (594989825716735849575579912485322708488745966302646454795956849251578405719251257761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594989825716735849575579912485322708488745966302646454795956849251578405719251257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594989825716735849575579912485322708488745966302646454795956849251578405719251257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (248074701790646357138091519385526736655094601743811136088026623493400566073761 : Int) * 594989825716735849575579912485322708488745966302646454795956849251578405719251257761 = (248074701790646357138091519385526736655094601743811136088026623493400566073761 : Int) * 594989825716735849575579912485322708488745966302646454795956849251578405719251257761 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP3 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 3 q11EdgeS004G027082P07LogP3 q11EdgeS004G027082P07LogP4 q11EdgeS004G027082P07LogP3_exact hBridge19
theorem q11EdgeS004G027082P07LogP5_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P07LogP5 := by
  have hBridge1 : q11EdgeS004G027082P07LogP5 = N3.frac (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049) (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP4 = N3.frac (248074701790646357138091519385526736655094601743811136088026623493400566073761) (594989825716735849575579912485322708488745966302646454795956849251578405719251257761) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (594989825716735849575579912485322708488745966302646454795956849251578405719251257761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (248074701790646357138091519385526736655094601743811136088026623493400566073761 : Int) * (22317503907809459209 : Int) * (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 : Int) = (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049 : Int) * 594989825716735849575579912485322708488745966302646454795956849251578405719251257761 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP4 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049) (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049 : Int) * 522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 = (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049 : Int) * 522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP4 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 4 q11EdgeS004G027082P07LogP4 q11EdgeS004G027082P07LogP5 q11EdgeS004G027082P07LogP4_exact hBridge19
theorem q11EdgeS004G027082P07LogP6_exact : (q11EdgeS004G027082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P07LogP6 := by
  have hBridge1 : q11EdgeS004G027082P07LogP6 = N3.frac (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241) (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241) := rfl
  have hBridge2 : q11EdgeS004G027082P07LogP5 = N3.frac (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049) (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201) := rfl
  have hBridge3 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hInt4 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge8 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge10 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge9.trans hBridge8
  have hInt11 : (522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5536408126641416323369042306257790249604450524173298224862358248597190507091081606618445814715049 : Int) * (22317503907809459209 : Int) * (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 : Int) = (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241 : Int) * 522560915879685034970782145757058968375475697830824399084279644083731708084987799749750588661177557996201 * 878268658208059948041 := rfl
  have hBridge15 : (q11EdgeS004G027082P07LogP5 * (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241) (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241 : Int) * 458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 = (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241 : Int) * 458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 := rfl
  have hBridge19 : (q11EdgeS004G027082P07LogP5 * (q11EdgeS004G027082P07LogY ^ 2)) = q11EdgeS004G027082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07LogY ^ 2) 5 q11EdgeS004G027082P07LogP5 q11EdgeS004G027082P07LogP6 q11EdgeS004G027082P07LogP5_exact hBridge19
def q11EdgeS004G027082P07LogPositive : QI := ⟨((408567005647 : Rat) / 1099511627776), ((408567005843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P07LogPositive_exact : logPos q11EdgeS004G027082P07LogArgument q11EdgeS004G027082P07LogK = q11EdgeS004G027082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082P07LogArgument q11EdgeS004G027082P07LogK q11EdgeS004G027082P07LogDown q11EdgeS004G027082P07LogUp q11EdgeS004G027082P07LogY q11EdgeS004G027082P07LogH0 q11EdgeS004G027082P07LogP6 q11EdgeS004G027082P07LogPositive
    q11EdgeS004G027082P07LogDown_exact q11EdgeS004G027082P07LogUp_exact q11EdgeS004G027082P07LogY_exact q11EdgeS004G027082P07LogH0_exact q11EdgeS004G027082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07LogDown = N3.frac (12455728637) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G027082P07LogUp = N3.frac (797166632769) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082P07LogY = N3.frac (-4724140547) (29635597821) := rfl
  have hBridge7 : q11EdgeS004G027082P07LogH0 = N3.frac (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452) (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685) := rfl
  have hBridge8 : q11EdgeS004G027082P07LogP6 = N3.frac (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241) (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (12455728637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12455728636 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (29635597821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29635597820 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4724140547 : Int) * 1 < (0 : Int) * 29635597821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724140546 rfl
  have hBridge16 : q11EdgeS004G027082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082P07LogY) = N3.frac (4724140547) (29635597821) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4724140547) (29635597821))
  have hInt18 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4724140547 : Int) * (9662691117288564346742727345052686695813452973397020961466353160596938845579722473616348954715415925179452 : Int) * (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) = (-45647910900319639529865885628129057070979788339702579053072123542197601524482538658618131819072163218109767444440244 : Int) * 29635597821 * 9580283457794225641131006005546081086883721126898447316545126808201747981558109662078760792121588563263685 := rfl
  have hBridge22 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0) = N3.frac (-45647910900319639529865885628129057070979788339702579053072123542197601524482538658618131819072163218109767444440244) (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-45647910900319639529865885628129057070979788339702579053072123542197601524482538658618131819072163218109767444440244 : Int) * (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) = (-91295821800639279059731771256258114141959576679405158106144247084395203048965077317236263638144326436219534888880488 : Int) * 1 * 283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) = N3.frac (-91295821800639279059731771256258114141959576679405158106144247084395203048965077317236263638144326436219534888880488) (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13601224262759938035095802704544505665863318765633162839121225127898247048606730363980570522726057991550230658581047178863852926359906861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4724140547 : Int) * (123558810001547856127694509756510517645044796423358512162618798110319665053012632148055257336418720463185047123936241 : Int) * (13601224262759938035095802704544505665863318765633162839121225127898247048606730363980570522726057991550230658581047178863852926359906861 : Int) = (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 29635597821 * 458948874421625862132656544547878775381337658814666191886746252787806957619825177070132926566214450840594387838822844135392241 := rfl
  have hBridge32 : ((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) = N3.frac (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827) (13601224262759938035095802704544505665863318765633162839121225127898247048606730363980570522726057991550230658581047178863852926359906861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (29635597821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4724140547 : Int) * (-4724140547 : Int) * (878268658208059948041 : Int) = (22317503907809459209 : Int) * 29635597821 * 29635597821 := rfl
  have hBridge37 : (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) = N3.frac (22317503907809459209) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082P07LogY ^ 2) = (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogY) := pow_two q11EdgeS004G027082P07LogY
  have hBridge39 : (q11EdgeS004G027082P07LogY ^ 2) = N3.frac (22317503907809459209) (878268658208059948041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 878268658208059948041 - (22317503907809459209 : Int) * 1) * (878268658208059948041 : Int) = (855951154300250488832 : Int) * 1 * 878268658208059948041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2)) = N3.frac (855951154300250488832) (878268658208059948041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13601224262759938035095802704544505665863318765633162839121225127898247048606730363980570522726057991550230658581047178863852926359906861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (878268658208059948041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13255606355530430018069100208584343359888496506230001937351498591987811592370095262470657283166161824841552076790645474500599442646761472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (855951154300250488832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 878268658208059948041 * (13255606355530430018069100208584343359888496506230001937351498591987811592370095262470657283166161824841552076790645474500599442646761472 : Int) = (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 13601224262759938035095802704544505665863318765633162839121225127898247048606730363980570522726057991550230658581047178863852926359906861 * (855951154300250488832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))) = N3.frac (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827) (13255606355530430018069100208584343359888496506230001937351498591987811592370095262470657283166161824841552076790645474500599442646761472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13255606355530430018069100208584343359888496506230001937351498591987811592370095262470657283166161824841552076790645474500599442646761472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * (6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 : Int) = (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 1 * 13255606355530430018069100208584343359888496506230001937351498591987811592370095262470657283166161824841552076790645474500599442646761472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2)))) = N3.frac (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827) (6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G027082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G027082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((797166632769 : Int) * 17179869184 - (12455728637 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (797166632768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12455728637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (797166632768 : Int) = (1 : Int) * 1099511627776 * (12455728637 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) / q11EdgeS004G027082P07LogDown) = N3.frac (1) (797166632768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-91295821800639279059731771256258114141959576679405158106144247084395203048965077317236263638144326436219534888880488 : Int) * 6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 - (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385) * (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) = (-10656104191970431917636890961974641329691009212337050144104080196675273378144144213575879206702945641200867084548520685611991559467052319 : Int) * 283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 * 6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) = N3.frac (-10656104191970431917636890961974641329691009212337050144104080196675273378144144213575879206702945641200867084548520685611991559467052319) (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10656104191970431917636890961974641329691009212337050144104080196675273378144144213575879206702945641200867084548520685611991559467052319 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680) * (3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000 : Int) = (1174365161695536805728585199249877948132651368377898163659090457467796129451808538738469294074489189180867672792999105792549303232131591156546487300881 : Int) * 33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogK : Rat) * L2.lo)) = N3.frac (1174365161695536805728585199249877948132651368377898163659090457467796129451808538738469294074489189180867672792999105792549303232131591156546487300881) (3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-91295821800639279059731771256258114141959576679405158106144247084395203048965077317236263638144326436219534888880488 : Int) * 6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 + (583709184267381359893764043170018433638915076414948525225020121857368108808395880033823548379494897109991101882292930350863827 : Int) * 283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385) * (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) = (-10656104186133340074963077363037000897990824875947899379954594944425072159570463125491920406364710157405918113448609666789062255958414049 : Int) * 283917427566368898876684369553499354573540517508683289782488057285312407410654662886380369661378783992515783834430385 * 6627803177765215009034550104292171679944248253115000968675749295993905796185047631235328641583080912420776038395322737250299721323380736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) = N3.frac (-10656104186133340074963077363037000897990824875947899379954594944425072159570463125491920406364710157405918113448609666789062255958414049) (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (797166632768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10656104186133340074963077363037000897990824875947899379954594944425072159570463125491920406364710157405918113448609666789062255958414049 : Int) * 797166632768 + (1 : Int) * 33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680) * (3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880 : Int) = (-968736744190160824791595865781834098668132867285809660937099405715386279507797294473526473453464636257422269182778243674007672083935299 : Int) * 33139015888826075045172750521460858399721241265575004843378746479969528980925238156176643207915404562103880191976613686251498606616903680 * 797166632768 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) / q11EdgeS004G027082P07LogDown)) = N3.frac (-968736744190160824791595865781834098668132867285809660937099405715386279507797294473526473453464636257422269182778243674007672083935299) (3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-968736744190160824791595865781834098668132867285809660937099405715386279507797294473526473453464636257422269182778243674007672083935299 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880) * (287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000 : Int) = (106760469296015434793984196343419270192910548428594712177325615712678365280518519869798741017517398841776186989973187128546392515313380822024955691309 : Int) * 3012637808075097731379340956496441672701931024143182258488976952724502634629567105106967564355945869282170926543328516931954418783354880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) / q11EdgeS004G027082P07LogDown)) + ((q11EdgeS004G027082P07LogK : Rat) * L2.hi)) = N3.frac (106760469296015434793984196343419270192910548428594712177325615712678365280518519869798741017517398841776186989973187128546392515313380822024955691309) (287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (408567005647 : Int) * 3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000 ≤ (1174365161695536805728585199249877948132651368377898163659090457467796129451808538738469294074489189180867672792999105792549303232131591156546487300881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1219614529084885335138595439757091516004064476383755668776027873978902092732034016427594106451426011079613883328136682765704593871354690806580988870656 rfl
  have hInt115 : (1174365161695536805728585199249877948132651368377898163659090457467796129451808538738469294074489189180867672792999105792549303232131591156546487300881 : Int) * 1099511627776 < ((408567005647 : Int)+1) * 3160382832415206436650538494249425735447048307950497135484575889584496400921367469422973938743153053484333056638394707322263584768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1940768303330321101511943054492334219442983831566741466708548015605594308189333452995379832291727042404719173310258024556558990896645309193419011129343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogK : Rat) * L2.lo))) = N3.frac (408567005647) 1099511627776 := root129_rdn_cert (408567005647 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((408567005843 : Int)-1) * 287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000 < (106760469296015434793984196343419270192910548428594712177325615712678365280518519869798741017517398841776186989973187128546392515313380822024955691309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124312667277899671022017251858549863697143781156498437831951004151793637687072445005326118156057664142452109572045735374718516682439984645433966198783 rfl
  have hInt119 : (106760469296015434793984196343419270192910548428594712177325615712678365280518519869798741017517398841776186989973187128546392515313380822024955691309 : Int) * 1099511627776 ≤ (408567005843 : Int) * 287307530219564221513685317659038703222458937086408830498597808144045127356487951765724903522104823044030277876217700665660325888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162994862941664550491668065800488839525315155929910392666646803992251489669415506760398785366047158901578168304171965290941809205560015354566033801216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) / q11EdgeS004G027082P07LogDown)) + ((q11EdgeS004G027082P07LogK : Rat) * L2.hi))) = N3.frac (408567005843) 1099511627776 := root129_rup_cert (408567005843 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082P07LogPositive.lo = N3.frac (408567005647) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G027082P07LogPositive.hi = N3.frac (408567005843) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (408567005647 : Int) * 1099511627776 = (408567005647 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogK : Rat) * L2.lo))) = q11EdgeS004G027082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (408567005843 : Int) * 1099511627776 = (408567005843 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082P07LogY * q11EdgeS004G027082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082P07LogY) * q11EdgeS004G027082P07LogP6) / ((1 : Rat) - (q11EdgeS004G027082P07LogY ^ 2))))) + ((q11EdgeS004G027082P07LogUp - q11EdgeS004G027082P07LogDown) / q11EdgeS004G027082P07LogDown)) + ((q11EdgeS004G027082P07LogK : Rat) * L2.hi))) = q11EdgeS004G027082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082P07LogValue : QI := ⟨((408567005647 : Rat) / 1099511627776), ((408567005843 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082P07LogValue_exact : logI q11EdgeS004G027082P07LogArgument = q11EdgeS004G027082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082P07LogArgument q11EdgeS004G027082P07LogK q11EdgeS004G027082P07LogPositive q11EdgeS004G027082P07LogValue q11EdgeS004G027082P07LogK_exact q11EdgeS004G027082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07LogArgument = N3.frac (838464515990782937410147999993509888866009) (578236372994944842813536376101648906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578236372994944842813536376101648906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578236372994944842813536376101648906640624 rfl
  have hInt7 : (0 : Int) * 578236372994944842813536376101648906640625 < (838464515990782937410147999993509888866009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838464515990782937410147999993509888866008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P07LogPositive.lo = N3.frac (408567005647) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G027082P07LogPositive.hi = N3.frac (408567005843) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082P07LogValue.lo = N3.frac (408567005647) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G027082P07LogValue.hi = N3.frac (408567005843) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (408567005647 : Int) * 1099511627776 = (408567005647 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G027082P07LogPositive.lo = q11EdgeS004G027082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408567005843 : Int) * 1099511627776 = (408567005843 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082P07LogPositive.hi = q11EdgeS004G027082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082P07AtanMagnitude : Rat := ((628189263521634782747 : Rat) / 666215254393750000000)
def q11EdgeS004G027082P07AtanReduced : Rat := ((628189263521634782747 : Rat) / 666215254393750000000)
def q11EdgeS004G027082P07AtanRatio : Rat := ((514111290905289130988 : Rat) / 4549428808139904348241)
def q11EdgeS004G027082P07AtanDown : Rat := ((124251057915 : Rat) / 1099511627776)
def q11EdgeS004G027082P07AtanUp : Rat := ((31062764479 : Rat) / 274877906944)
def q11EdgeS004G027082P07AtanIndex : Nat := 3
theorem q11EdgeS004G027082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082P07AtanArgument = q11EdgeS004G027082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082P07AtanArgument = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt5 : (0 : Int) * 666215254393750000000 ≤ (628189263521634782747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628189263521634782747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P07AtanMagnitude = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hInt8 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628189263521634782747 : Int) * 666215254393750000000 = (628189263521634782747 : Int) * 666215254393750000000 := rfl
  have hBridge11 : q11EdgeS004G027082P07AtanArgument = q11EdgeS004G027082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082P07AtanMagnitude = q11EdgeS004G027082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G027082P07AtanMagnitude = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (628189263521634782747 : Int) * 1 ≤ (1 : Int) * 666215254393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38025990872115217253 rfl
  have hBridge6 : q11EdgeS004G027082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082P07AtanReduced = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hInt8 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628189263521634782747 : Int) * 666215254393750000000 = (628189263521634782747 : Int) * 666215254393750000000 := rfl
  have hBridge11 : q11EdgeS004G027082P07AtanMagnitude = q11EdgeS004G027082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082P07AtanIndex_exact : atIdx q11EdgeS004G027082P07AtanReduced = q11EdgeS004G027082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G027082P07AtanReduced = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt12 : (1 : Int) * 666215254393750000000 ≤ (628189263521634782747 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4359298853779328261976 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt24 : (3 : Int) * 666215254393750000000 ≤ (628189263521634782747 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3026868344991828261976 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt36 : (5 : Int) * 666215254393750000000 ≤ (628189263521634782747 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1694437836204328261976 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G027082P07AtanIndex]
theorem q11EdgeS004G027082P07AtanRatio_exact : (q11EdgeS004G027082P07AtanReduced - (q11EdgeS004G027082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082P07AtanReduced * ((q11EdgeS004G027082P07AtanIndex : Rat) / 4)) = q11EdgeS004G027082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G027082P07AtanReduced = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G027082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G027082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G027082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((628189263521634782747 : Int) * 4 - (3 : Int) * 666215254393750000000) * (666215254393750000000 : Int) = (128527822726322282747 : Int) * 666215254393750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082P07AtanReduced - ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (128527822726322282747) (666215254393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (628189263521634782747 : Int) * (3 : Int) * (2664861017575000000000 : Int) = (1884567790564904348241 : Int) * 666215254393750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082P07AtanReduced * ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1884567790564904348241) (2664861017575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2664861017575000000000 + (1884567790564904348241 : Int) * 1) * (2664861017575000000000 : Int) = (4549428808139904348241 : Int) * 1 * 2664861017575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082P07AtanReduced * ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4549428808139904348241) (2664861017575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (666215254393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2664861017575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4549428808139904348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4549428808139904348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (128527822726322282747 : Int) * 2664861017575000000000 * (4549428808139904348241 : Int) = (514111290905289130988 : Int) * 666215254393750000000 * (4549428808139904348241 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P07AtanReduced - ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P07AtanReduced * ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (514111290905289130988) (4549428808139904348241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082P07AtanRatio = N3.frac (514111290905289130988) (4549428808139904348241) := rfl
  have hInt35 : (4549428808139904348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4549428808139904348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (514111290905289130988 : Int) * 4549428808139904348241 = (514111290905289130988 : Int) * 4549428808139904348241 := rfl
  have hBridge38 : ((q11EdgeS004G027082P07AtanReduced - ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082P07AtanReduced * ((q11EdgeS004G027082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082P07AtanDown_exact : rdn q11EdgeS004G027082P07AtanRatio = q11EdgeS004G027082P07AtanDown := by
  have hBridge1 : q11EdgeS004G027082P07AtanRatio = N3.frac (514111290905289130988) (4549428808139904348241) := rfl
  have hInt2 : 0 < (4549428808139904348241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124251057915 : Int) * 4549428808139904348241 ≤ (514111290905289130988 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 934438464683543745173 rfl
  have hInt4 : (514111290905289130988 : Int) * 1099511627776 < ((124251057915 : Int)+1) * 4549428808139904348241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3614990343456360603067 rfl
  have hBridge5 : (rdn q11EdgeS004G027082P07AtanRatio) = N3.frac (124251057915) 1099511627776 := root129_rdn_cert (124251057915 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124251057915 : Int) * 1099511627776 = (124251057915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082P07AtanRatio) = q11EdgeS004G027082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082P07AtanUp_exact : rup q11EdgeS004G027082P07AtanRatio = q11EdgeS004G027082P07AtanUp := by
  have hBridge1 : q11EdgeS004G027082P07AtanRatio = N3.frac (514111290905289130988) (4549428808139904348241) := rfl
  have hInt2 : 0 < (4549428808139904348241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124251057916 : Int)-1) * 4549428808139904348241 < (514111290905289130988 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934438464683543745172 rfl
  have hInt4 : (514111290905289130988 : Int) * 1099511627776 ≤ (124251057916 : Int) * 4549428808139904348241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3614990343456360603068 rfl
  have hBridge5 : (rup q11EdgeS004G027082P07AtanRatio) = N3.frac (124251057916) 1099511627776 := root129_rup_cert (124251057916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082P07AtanUp = N3.frac (31062764479) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124251057916 : Int) * 274877906944 = (31062764479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082P07AtanRatio) = q11EdgeS004G027082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082P07AtanH0 : Rat := ((197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G027082P07AtanH1 : Rat := ((163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G027082P07AtanH2 : Rat := ((134818448509813364969505469742932063503131839869867470626789944308669287877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G027082P07AtanH3 : Rat := ((15918507310121084523789949219801151886080188972311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G027082P07AtanH4 : Rat := ((13159239087223950764442911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082P07AtanP1 : Rat := ((15438325392996684147225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082P07AtanP2 : Rat := ((238341890940046222020808546963729625475200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082P07AtanP3 : Rat := ((3679599667114561923397092065357664162831976100003988970313912015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082P07AtanP4 : Rat := ((56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082P07AtanP5 : Rat := ((877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082P07AtanP6 : Rat := ((13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082P07AtanH6_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 6 0 = q11EdgeS004G027082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082P07AtanH5_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 5 1 = q11EdgeS004G027082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15438325392996684147225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH6)) = q11EdgeS004G027082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 5 0 q11EdgeS004G027082P07AtanH6 q11EdgeS004G027082P07AtanH5 q11EdgeS004G027082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0f93c1a5b820287 : q11EdgeS004G027082P07AtanH4 = N3.frac (13159239087223950764442911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanH4_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 4 2 = q11EdgeS004G027082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH4 = N3.frac (13159239087223950764442911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0f93c1a5b820287
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15438325392996684147225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15438325392996684147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH5) = N3.frac (-15438325392996684147225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15438325392996684147225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13159239087223950764442911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH5)) = N3.frac (13159239087223950764442911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13159239087223950764442911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13159239087223950764442911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH5)) = q11EdgeS004G027082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 4 1 q11EdgeS004G027082P07AtanH5 q11EdgeS004G027082P07AtanH4 q11EdgeS004G027082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4454e556203c4620 : q11EdgeS004G027082P07AtanH3 = N3.frac (15918507310121084523789949219801151886080188972311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanH3_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 3 3 = q11EdgeS004G027082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH3 = N3.frac (15918507310121084523789949219801151886080188972311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4454e556203c4620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH4 = N3.frac (13159239087223950764442911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0f93c1a5b820287
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15438325392996684147225 : Int) * (13159239087223950764442911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22572957216978225207226277153994475733581285775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH4) = N3.frac (-22572957216978225207226277153994475733581285775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22572957216978225207226277153994475733581285775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15918507310121084523789949219801151886080188972311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH4)) = N3.frac (15918507310121084523789949219801151886080188972311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15918507310121084523789949219801151886080188972311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15918507310121084523789949219801151886080188972311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH4)) = q11EdgeS004G027082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 3 2 q11EdgeS004G027082P07AtanH4 q11EdgeS004G027082P07AtanH3 q11EdgeS004G027082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf0a1ccb344203de : q11EdgeS004G027082P07AtanH2 = N3.frac (134818448509813364969505469742932063503131839869867470626789944308669287877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanH2_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 2 4 = q11EdgeS004G027082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH2 = N3.frac (134818448509813364969505469742932063503131839869867470626789944308669287877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf0a1ccb344203de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH3 = N3.frac (15918507310121084523789949219801151886080188972311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4454e556203c4620
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15438325392996684147225 : Int) * (15918507310121084523789949219801151886080188972311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-245755095624445681681687562854532443116884037911037829714746638172486975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH3) = N3.frac (-245755095624445681681687562854532443116884037911037829714746638172486975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-245755095624445681681687562854532443116884037911037829714746638172486975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134818448509813364969505469742932063503131839869867470626789944308669287877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH3)) = N3.frac (134818448509813364969505469742932063503131839869867470626789944308669287877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134818448509813364969505469742932063503131839869867470626789944308669287877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134818448509813364969505469742932063503131839869867470626789944308669287877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH3)) = q11EdgeS004G027082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 2 3 q11EdgeS004G027082P07AtanH3 q11EdgeS004G027082P07AtanH2 q11EdgeS004G027082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e40f82ed4270e75 : q11EdgeS004G027082P07AtanH1 = N3.frac (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanH1_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 1 5 = q11EdgeS004G027082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH1 = N3.frac (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e40f82ed4270e75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH2 = N3.frac (134818448509813364969505469742932063503131839869867470626789944308669287877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf0a1ccb344203de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15438325392996684147225 : Int) * (134818448509813364969505469742932063503131839869867470626789944308669287877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-416274215414693528794576100984747007150412807734076290277965893521244964928907632829247155138265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH2) = N3.frac (-416274215414693528794576100984747007150412807734076290277965893521244964928907632829247155138265) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-416274215414693528794576100984747007150412807734076290277965893521244964928907632829247155138265 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH2)) = N3.frac (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH2)) = q11EdgeS004G027082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 1 4 q11EdgeS004G027082P07AtanH2 q11EdgeS004G027082P07AtanH1 q11EdgeS004G027082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_242543760ed4b8ef : q11EdgeS004G027082P07AtanH0 = N3.frac (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanH0_exact : hsum (-q11EdgeS004G027082P07AtanDown ^ 2) 0 6 = q11EdgeS004G027082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge8 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (-15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082P07AtanH0 = N3.frac (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_242543760ed4b8ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082P07AtanH1 = N3.frac (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e40f82ed4270e75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15438325392996684147225 : Int) * (163222179119665995758032943072101271802957009798260034415088306121747183990322599453280339228701557 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-839959037534464235758098259070479027526786350942879610757788812003813344687438869504487677165858302918684156527524909775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH1) = N3.frac (-839959037534464235758098259070479027526786350942879610757788812003813344687438869504487677165858302918684156527524909775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-839959037534464235758098259070479027526786350942879610757788812003813344687438869504487677165858302918684156527524909775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH1)) = N3.frac (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082P07AtanDown ^ 2)) * q11EdgeS004G027082P07AtanH1)) = q11EdgeS004G027082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082P07AtanDown ^ 2) 0 5 q11EdgeS004G027082P07AtanH1 q11EdgeS004G027082P07AtanH0 q11EdgeS004G027082P07AtanH1_exact hBridge33
theorem q11EdgeS004G027082P07AtanP0_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_56807bad8d01201a : q11EdgeS004G027082P07AtanP1 = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP1_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP1 = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56807bad8d01201a
  have hBridge2 : q11EdgeS004G027082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP0 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15438325392996684147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15438325392996684147225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP0 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 0 q11EdgeS004G027082P07AtanP0 q11EdgeS004G027082P07AtanP1 q11EdgeS004G027082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_88b1c123e6f010cf : q11EdgeS004G027082P07AtanP2 = N3.frac (238341890940046222020808546963729625475200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP2_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP2 = N3.frac (238341890940046222020808546963729625475200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88b1c123e6f010cf
  have hBridge2 : q11EdgeS004G027082P07AtanP1 = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56807bad8d01201a
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15438325392996684147225 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238341890940046222020808546963729625475200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP1 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (238341890940046222020808546963729625475200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238341890940046222020808546963729625475200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238341890940046222020808546963729625475200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP1 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 1 q11EdgeS004G027082P07AtanP1 q11EdgeS004G027082P07AtanP2 q11EdgeS004G027082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a110b7ce5c7c56a : q11EdgeS004G027082P07AtanP3 = N3.frac (3679599667114561923397092065357664162831976100003988970313912015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP3_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP3 = N3.frac (3679599667114561923397092065357664162831976100003988970313912015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a110b7ce5c7c56a
  have hBridge2 : q11EdgeS004G027082P07AtanP2 = N3.frac (238341890940046222020808546963729625475200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88b1c123e6f010cf
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238341890940046222020808546963729625475200625 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3679599667114561923397092065357664162831976100003988970313912015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP2 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (3679599667114561923397092065357664162831976100003988970313912015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3679599667114561923397092065357664162831976100003988970313912015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3679599667114561923397092065357664162831976100003988970313912015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP2 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 2 q11EdgeS004G027082P07AtanP2 q11EdgeS004G027082P07AtanP3 q11EdgeS004G027082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a1e37be88156e5c : q11EdgeS004G027082P07AtanP4 = N3.frac (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP4_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP4 = N3.frac (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a1e37be88156e5c
  have hBridge2 : q11EdgeS004G027082P07AtanP3 = N3.frac (3679599667114561923397092065357664162831976100003988970313912015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a110b7ce5c7c56a
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3679599667114561923397092065357664162831976100003988970313912015625 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP3 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP3 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 3 q11EdgeS004G027082P07AtanP3 q11EdgeS004G027082P07AtanP4 q11EdgeS004G027082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fccbc90eac133e0 : q11EdgeS004G027082P07AtanP5 = N3.frac (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP5_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP5 = N3.frac (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fccbc90eac133e0
  have hBridge2 : q11EdgeS004G027082P07AtanP4 = N3.frac (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a1e37be88156e5c
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56806856976876887371285156358573436687063136724978845861879259147652965487846884000390625 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP4 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP4 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 4 q11EdgeS004G027082P07AtanP4 q11EdgeS004G027082P07AtanP5 q11EdgeS004G027082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_930ee2d2289e9756 : q11EdgeS004G027082P07AtanP6 = N3.frac (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanP6_exact : (q11EdgeS004G027082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G027082P07AtanP6 = N3.frac (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_930ee2d2289e9756
  have hBridge2 : q11EdgeS004G027082P07AtanP5 = N3.frac (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fccbc90eac133e0
  have hBridge3 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124251057915 : Int) * (124251057915 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15438325392996684147225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082P07AtanDown ^ 2) = (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanDown) := pow_two q11EdgeS004G027082P07AtanDown
  have hBridge10 : (q11EdgeS004G027082P07AtanDown ^ 2) = N3.frac (15438325392996684147225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877002742562449300964566843116716262520136733670391688348773811681370903834619492938806151537552826645009765625 : Int) * (15438325392996684147225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082P07AtanP5 * (q11EdgeS004G027082P07AtanDown ^ 2)) = N3.frac (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082P07AtanP5 * (q11EdgeS004G027082P07AtanDown ^ 2)) = q11EdgeS004G027082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082P07AtanDown ^ 2) 5 q11EdgeS004G027082P07AtanP5 q11EdgeS004G027082P07AtanP6 q11EdgeS004G027082P07AtanP5_exact hBridge19
def q11EdgeS004G027082P07AtanSeries : QI := ⟨((386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665 : Rat) / (1001 * 2 ^ 520)), ((386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G027082P07AtanShifted : QI := ⟨((1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082P07AtanPositive : QI := ⟨((1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Rat) / (477313995361328125 * 2 ^ 520)), ((1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082P07AtanValue : QI := ⟨((51953944901 : Rat) / 68719476736), ((415631559209 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d4694c7035fb3c03 : q11EdgeS004G027082P07AtanSeries.lo = N3.frac (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eae375a902480595 : q11EdgeS004G027082P07AtanSeries.hi = N3.frac (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanSeries_exact : atser q11EdgeS004G027082P07AtanRatio = q11EdgeS004G027082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082P07AtanRatio q11EdgeS004G027082P07AtanDown q11EdgeS004G027082P07AtanUp q11EdgeS004G027082P07AtanH0 q11EdgeS004G027082P07AtanP6 q11EdgeS004G027082P07AtanSeries
    q11EdgeS004G027082P07AtanDown_exact q11EdgeS004G027082P07AtanUp_exact q11EdgeS004G027082P07AtanH0_exact q11EdgeS004G027082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07AtanDown = N3.frac (124251057915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082P07AtanUp = N3.frac (31062764479) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G027082P07AtanH0 = N3.frac (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_242543760ed4b8ef
  have hBridge7 : q11EdgeS004G027082P07AtanP6 = N3.frac (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_930ee2d2289e9756
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124251057915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124251057915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (124251057915 : Int) * (197993281575157497167747677985161435295860559696907330877202981641626053550609333116978204525404754717645860085374032080177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (24600874695775796605836265207441064007570495562664747615211415425164360554489651632657186360278781267238585233927795704431140350450955 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) = N3.frac (24600874695775796605836265207441064007570495562664747615211415425164360554489651632657186360278781267238585233927795704431140350450955) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124251057915 : Int) * (13539453710229594919378763379209247769297259555987721070609296573078760232910056189202670923200077563389818396324476066053750244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) = N3.frac (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat)) = N3.frac (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((24600874695775796605836265207441064007570495562664747615211415425164360554489651632657186360278781267238585233927795704431140350450955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) - ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat))) = N3.frac (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((24600874695775796605836265207441064007570495562664747615211415425164360554489651632657186360278781267238585233927795704431140350450955 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1682291447087199026274720484451209351486538355941817515773141512839020067555706280550525262551219354461240409283044898815275887087662186279296875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (386628223862887635265661510371129875770916442417552054548126581633433921035577816631279192247382489117485837357705382691092541264678972455524012562999412634415 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) + ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat))) = N3.frac (386628223862887635265661510371129875770916442417552054548126581633433921035577816631279192247382489117485837357705382691092541264678972455524012562999412634415) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31062764479 : Int) * 1099511627776 - (124251057915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082P07AtanUp - q11EdgeS004G027082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((386628223862887635265661510371129875770916442417552054548126581633433921035577816631279192247382489117485837357705382691092541264678972455524012562999412634415 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) + ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P07AtanUp - q11EdgeS004G027082P07AtanDown)) = N3.frac (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082P07AtanSeries.lo = N3.frac (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4694c7035fb3c03
  have hBridge52 : q11EdgeS004G027082P07AtanSeries.hi = N3.frac (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eae375a902480595
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) - ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat))) = q11EdgeS004G027082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanH0) + ((q11EdgeS004G027082P07AtanDown * q11EdgeS004G027082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G027082P07AtanUp - q11EdgeS004G027082P07AtanDown)) = q11EdgeS004G027082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72ab1900db3402d9 : q11EdgeS004G027082P07AtanShifted.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57c86bbcd8d66e52 : q11EdgeS004G027082P07AtanShifted.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanShifted_exact : atanS q11EdgeS004G027082P07AtanReduced = q11EdgeS004G027082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082P07AtanReduced q11EdgeS004G027082P07AtanRatio q11EdgeS004G027082P07AtanIndex q11EdgeS004G027082P07AtanSeries q11EdgeS004G027082P07AtanShifted
    q11EdgeS004G027082P07AtanIndex_exact q11EdgeS004G027082P07AtanRatio_exact q11EdgeS004G027082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082P07AtanSeries.lo = N3.frac (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4694c7035fb3c03
  have hBridge9 : q11EdgeS004G027082P07AtanSeries.hi = N3.frac (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eae375a902480595
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (386628223862628562382810081721083568816310956177423127641311541736004857242600607540875613480177708227052949577118351668062952350261419968912512586312400915665 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G027082P07AtanSeries.lo) = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (386628223866012505564527818594742854597939401889606401288934217755443937152162813741837777633122915526652392820836369449145069294197315879178980136591009100591 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G027082P07AtanSeries.hi) = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082P07AtanShifted.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72ab1900db3402d9
  have hBridge21 : q11EdgeS004G027082P07AtanShifted.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c86bbcd8d66e52
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G027082P07AtanSeries.lo) = q11EdgeS004G027082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G027082P07AtanSeries.hi) = q11EdgeS004G027082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b5d2f3bf6f6a38a1 : q11EdgeS004G027082P07AtanPositive.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5789594705473baa : q11EdgeS004G027082P07AtanPositive.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082P07AtanPositive_exact : atanP q11EdgeS004G027082P07AtanMagnitude = q11EdgeS004G027082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082P07AtanMagnitude q11EdgeS004G027082P07AtanReduced q11EdgeS004G027082P07AtanShifted q11EdgeS004G027082P07AtanPositive
    q11EdgeS004G027082P07AtanReduced_exact q11EdgeS004G027082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07AtanMagnitude = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hInt5 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (628189263521634782747 : Int) * 1 ≤ (1 : Int) * 666215254393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38025990872115217253 rfl
  have hBridge8 : q11EdgeS004G027082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P07AtanShifted.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72ab1900db3402d9
  have hBridge10 : q11EdgeS004G027082P07AtanShifted.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57c86bbcd8d66e52
  have hBridge11 : q11EdgeS004G027082P07AtanPositive.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5d2f3bf6f6a38a1
  have hBridge12 : q11EdgeS004G027082P07AtanPositive.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5789594705473baa
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G027082P07AtanShifted.lo = q11EdgeS004G027082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G027082P07AtanShifted.hi = q11EdgeS004G027082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G027082P07AtanValue_exact : atanI q11EdgeS004G027082P07AtanArgument = q11EdgeS004G027082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082P07AtanArgument q11EdgeS004G027082P07AtanMagnitude q11EdgeS004G027082P07AtanPositive q11EdgeS004G027082P07AtanValue
    q11EdgeS004G027082P07AtanMagnitude_exact q11EdgeS004G027082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07AtanArgument = N3.frac (628189263521634782747) (666215254393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (666215254393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666215254393749999999 rfl
  have hInt7 : (0 : Int) * 666215254393750000000 ≤ (628189263521634782747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628189263521634782747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082P07AtanPositive.lo = N3.frac (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5d2f3bf6f6a38a1
  have hBridge10 : q11EdgeS004G027082P07AtanPositive.hi = N3.frac (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5789594705473baa
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (831263118416 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1178003862007352914841621077459408983483841012056825927318509448628297069696426243606945115558492262675551620652589211906914833621042024355210681679734638150197710005706162176 rfl
  have hInt13 : (1238627161637970041033553025978103872809955913771206793649188878211923683230564953342235896406895167184007350262419997194569987055884841207043370294205162581338042260677136901 : Int) * 1099511627776 < ((831263118416 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 460328137244666091099980365802804392200588331987727999817877881103817895404113371112131565650622767978467164753254603633198403280173614867980246378748049849802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS004G027082P07AtanPositive.lo) = N3.frac (831263118416) 1099511627776 := root129_rdn_cert (831263118416 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((831263118418 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1313832667413127822252195089752949771826022978468496291229885866414274600559717515608069022317514022099962840857554657286726358128944713861110599275213647628616121613302104063 rfl
  have hInt17 : (1238627161639583630885482484645169806010781074304217043241429225305105676842360443207674609726786016370755275231077050086228891011243027966855747797253328076807227756606713339 : Int) * 1099511627776 ≤ (831263118418 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324499331838891183689406353509263603858406365576057635906501463317840364540822099111007658891601008554055944548289158253386878772270925362080328783269040371383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS004G027082P07AtanPositive.hi) = N3.frac (831263118418) 1099511627776 := root129_rup_cert (831263118418 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082P07AtanValue.lo = N3.frac (51953944901) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G027082P07AtanValue.hi = N3.frac (415631559209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (831263118416 : Int) * 68719476736 = (51953944901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082P07AtanPositive.lo) = q11EdgeS004G027082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (831263118418 : Int) * 549755813888 = (415631559209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082P07AtanPositive.hi) = q11EdgeS004G027082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082P07 : EV := ⟨⟨((-2818357923 : Rat) / 274877906944), ((-11273431609 : Rat) / 1099511627776)⟩, ⟨((408567005647 : Rat) / 2199023255552), ((408567005843 : Rat) / 2199023255552)⟩, ⟨((51953944901 : Rat) / 68719476736), ((415631559209 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082P07AtU_exact : edge q11EdgeS004G027082P07U q11EdgeS004G027082Y = q11EdgeS004G027082P07 := by
  refine q11Edge082_exact q11EdgeS004G027082P07U q11EdgeS004G027082Y q11EdgeS004G027082P07LogArgument q11EdgeS004G027082P07AtanArgument q11EdgeS004G027082P07LogValue q11EdgeS004G027082P07AtanValue q11EdgeS004G027082P07
    q11EdgeS004G027082P07LogArgument_exact q11EdgeS004G027082P07AtanArgument_exact q11EdgeS004G027082P07LogValue_exact q11EdgeS004G027082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082P07U = N3.frac (628189263521634782747) (760418551190687905625) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (760418551190687905625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 760418551190687905624 rfl
  have hInt18 : (0 : Int) * 760418551190687905625 ≤ (628189263521634782747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628189263521634782747 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082P07LogValue.lo = N3.frac (408567005647) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G027082P07LogValue.hi = N3.frac (408567005843) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (408567005647 : Int) * (2199023255552 : Int) = (408567005647 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) = N3.frac (408567005647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (408567005843 : Int) * (2199023255552 : Int) = (408567005843 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) = N3.frac (408567005843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082P07AtanValue.lo = N3.frac (51953944901) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G027082P07AtanValue.hi = N3.frac (415631559209) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((408567005647 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1790456249905 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1790456249905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (628189263521634782747 : Int) * (-1790456249905 : Int) * (334435615604296336834776006656000 : Int) = (-224949078599106005390440602877807 : Int) * 760418551190687905625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) - (1 : Rat))) = N3.frac (-224949078599106005390440602877807) (334435615604296336834776006656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (653194561727141282880421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (51953944901 : Int) * (653194561727141282880421888 : Int) = (432656382737232320734609375 : Int) * 1216669681905100649 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.lo) = N3.frac (432656382737232320734609375) (653194561727141282880421888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (653194561727141282880421888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (334435615604296336834776006656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-224949078599106005390440602877807 : Int) * 653194561727141282880421888 + (432656382737232320734609375 : Int) * 334435615604296336834776006656000) * (334435615604296336834776006656000 : Int) = (-3429010637643057174320602877807 : Int) * 334435615604296336834776006656000 * 653194561727141282880421888 := rfl
  have hBridge57 : ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.lo)) = N3.frac (-3429010637643057174320602877807) (334435615604296336834776006656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((408567005843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1790456249709 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1790456249709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (760418551190687905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (628189263521634782747 : Int) * (-1790456249709 : Int) * (1672178078021481684173880033280000 : Int) = (-1124745392872404931301962596970623 : Int) * 760418551190687905625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1124745392872404931301962596970623) (1672178078021481684173880033280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (415631559209 : Int) * (5225556493817130263043375104 : Int) = (3461251061906186256556796875 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.hi) = N3.frac (3461251061906186256556796875) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1124745392872404931301962596970623 : Int) * 5225556493817130263043375104 + (3461251061906186256556796875 : Int) * 1672178078021481684173880033280000) * (1672178078021481684173880033280000 : Int) = (-17145053062425329203787596970623 : Int) * 1672178078021481684173880033280000 * 5225556493817130263043375104 := rfl
  have hBridge77 : ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.hi)) = N3.frac (-17145053062425329203787596970623) (1672178078021481684173880033280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (334435615604296336834776006656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-11273431692 : Int) * 334435615604296336834776006656000 ≤ (-3429010637643057174320602877807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30866561230389744085708746784768 rfl
  have hInt80 : (-3429010637643057174320602877807 : Int) * 1099511627776 < ((-11273431692 : Int)+1) * 334435615604296336834776006656000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303569054373906592749067259871231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.lo))) = N3.frac (-11273431692) 1099511627776 := root129_rdn_cert (-11273431692 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1672178078021481684173880033280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-11273431609 : Int)-1) * 1672178078021481684173880033280000 < (-17145053062425329203787596970623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343250422092685133797462797975551 rfl
  have hInt84 : (-17145053062425329203787596970623 : Int) * 1099511627776 ≤ (-11273431609 : Int) * 1672178078021481684173880033280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328927655928796550376417235304448 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.hi))) = N3.frac (-11273431609) 1099511627776 := root129_rup_cert (-11273431609 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082P07.g.lo = N3.frac (-2818357923) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-11273431692 : Int) * 274877906944 = (-2818357923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.lo))) = q11EdgeS004G027082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082P07.g.hi = N3.frac (-11273431609) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-11273431609 : Int) * 1099511627776 = (-11273431609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082P07AtanValue.hi))) = q11EdgeS004G027082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082P07.l.lo = N3.frac (408567005647) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (408567005647 : Int) * 2199023255552 = (408567005647 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.lo) = q11EdgeS004G027082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082P07.l.hi = N3.frac (408567005843) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (408567005843 : Int) * 2199023255552 = (408567005843 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082P07LogValue.hi) = q11EdgeS004G027082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082P07.a.lo = N3.frac (51953944901) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (51953944901 : Int) * 68719476736 = (51953944901 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G027082P07AtanValue.lo = q11EdgeS004G027082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082P07.a.hi = N3.frac (415631559209) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415631559209 : Int) * 549755813888 = (415631559209 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082P07AtanValue.hi = q11EdgeS004G027082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082P07_exact : edge (q11EdgeS004G027082X - pinnedEdge 7) q11EdgeS004G027082Y = q11EdgeS004G027082P07 := by
  rw [q11EdgeS004G027082P07U_exact]
  exact q11EdgeS004G027082P07AtU_exact

end Li2Lean.P0.Q11Data
end
