/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G001.Coordinates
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
def q11EdgeS003G001082P05U : Rat := ((3806112764579690528893 : Rat) / 2521836944420902722500)
def q11EdgeS003G001082P05LogArgument : Rat := ((14772782177290594656370782289792246067805449 : Rat) / 6359661574246155207038519181807912006250000)
def q11EdgeS003G001082P05AtanArgument : Rat := ((3806112764579690528893 : Rat) / 535058688925000000000)
theorem q11EdgeS003G001082P05U_exact : q11EdgeS003G001082X - pinnedEdge 5 = q11EdgeS003G001082P05U := by
  have hBridge1 : q11EdgeS003G001082X = N3.frac (12025440181895960822161) (5043673888841805445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5043673888841805445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025440181895960822161 : Int) * 32 - (28 : Int) * 5043673888841805445000) * (2521836944420902722500 : Int) = (3806112764579690528893 : Int) * 5043673888841805445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G001082X - pinnedEdge 5) = N3.frac (3806112764579690528893) (2521836944420902722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G001082P05U = N3.frac (3806112764579690528893) (2521836944420902722500) := rfl
  have hInt9 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3806112764579690528893 : Int) * 2521836944420902722500 = (3806112764579690528893 : Int) * 2521836944420902722500 := rfl
  have hBridge12 : (q11EdgeS003G001082X - pinnedEdge 5) = q11EdgeS003G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G001082P05LogArgument_exact : q11EdgeS003G001082P05U ^ 2 + q11EdgeS003G001082Y ^ 2 = q11EdgeS003G001082P05LogArgument := by
  have hBridge1 : q11EdgeS003G001082P05U = N3.frac (3806112764579690528893) (2521836944420902722500) := rfl
  have hInt2 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3806112764579690528893 : Int) * (3806112764579690528893 : Int) * (6359661574246155207038519181807912006250000 : Int) = (14486494376696454738715157289792246067805449 : Int) * 2521836944420902722500 * 2521836944420902722500 := rfl
  have hBridge6 : (q11EdgeS003G001082P05U * q11EdgeS003G001082P05U) = N3.frac (14486494376696454738715157289792246067805449) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05U ^ 2) = (q11EdgeS003G001082P05U * q11EdgeS003G001082P05U) := pow_two q11EdgeS003G001082P05U
  have hBridge8 : (q11EdgeS003G001082P05U ^ 2) = N3.frac (14486494376696454738715157289792246067805449) (6359661574246155207038519181807912006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt10 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214023475570000000 : Int) * (214023475570000000 : Int) * (1017545851879384833126163069089265921 : Int) = (45806048095062386824900000000000000 : Int) * 1008734777768361089 * 1008734777768361089 := rfl
  have hBridge14 : (q11EdgeS003G001082Y * q11EdgeS003G001082Y) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G001082Y ^ 2) = (q11EdgeS003G001082Y * q11EdgeS003G001082Y) := pow_two q11EdgeS003G001082Y
  have hBridge16 : (q11EdgeS003G001082Y ^ 2) = N3.frac (45806048095062386824900000000000000) (1017545851879384833126163069089265921) := hBridge15.trans hBridge14
  have hInt17 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017545851879384833126163069089265921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14486494376696454738715157289792246067805449 : Int) * 1017545851879384833126163069089265921 + (45806048095062386824900000000000000 : Int) * 6359661574246155207038519181807912006250000) * (6359661574246155207038519181807912006250000 : Int) = (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 * 1017545851879384833126163069089265921 := rfl
  have hBridge21 : ((q11EdgeS003G001082P05U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G001082P05LogArgument = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := rfl
  have hInt23 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 = (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 := rfl
  have hBridge26 : ((q11EdgeS003G001082P05U ^ 2) + (q11EdgeS003G001082Y ^ 2)) = q11EdgeS003G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G001082P05AtanArgument_exact : q11EdgeS003G001082P05U / q11EdgeS003G001082Y = q11EdgeS003G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G001082P05U = N3.frac (3806112764579690528893) (2521836944420902722500) := rfl
  have hBridge2 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
  have hInt3 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214023475570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3806112764579690528893 : Int) * 1008734777768361089 * (535058688925000000000 : Int) = (3806112764579690528893 : Int) * 2521836944420902722500 * (214023475570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G001082P05U / q11EdgeS003G001082Y) = N3.frac (3806112764579690528893) (535058688925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G001082P05AtanArgument = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hInt10 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3806112764579690528893 : Int) * 535058688925000000000 = (3806112764579690528893 : Int) * 535058688925000000000 := rfl
  have hBridge13 : (q11EdgeS003G001082P05U / q11EdgeS003G001082Y) = q11EdgeS003G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G001082P05LogK : Int := 1
def q11EdgeS003G001082P05LogDown : Rat := ((638510618407 : Rat) / 549755813888)
def q11EdgeS003G001082P05LogUp : Rat := ((1277021236815 : Rat) / 1099511627776)
def q11EdgeS003G001082P05LogY : Rat := ((88754804519 : Rat) / 1188266432295)
theorem q11EdgeS003G001082P05LogK_exact : logRed q11EdgeS003G001082P05LogArgument = q11EdgeS003G001082P05LogK := by
  have hBridge1 : q11EdgeS003G001082P05LogArgument = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := rfl
  have hInt2 : (6359661574246155207038519181807912006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1177469146726781112351780895066084997617049 : Int) * 14772782177290594656370782289792246067805449 + (-2735129066539490971592978422689000909843510 : Int) * 6359661574246155207038519181807912006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G001082P05LogArgument.num = (14772782177290594656370782289792246067805449 : Int) ∧ q11EdgeS003G001082P05LogArgument.den = (6359661574246155207038519181807912006250000 : Nat) := N3.canonical hInt2 (1177469146726781112351780895066084997617049) (-2735129066539490971592978422689000909843510) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14772782177290594656370782289792246067805449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14772782177290594656370782289792246067805449 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14772782177290594656370782289792246067805449 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6359661574246155207038519181807912006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6359661574246155207038519181807912006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6359661574246155207038519181807912006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12719323148492310414077038363615824012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14772782177290594656370782289792246067805449 : Int) * 1 * (12719323148492310414077038363615824012500000 : Int) = (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G001082P05LogArgument / pow2z (1 : Int)) = N3.frac (14772782177290594656370782289792246067805449) (12719323148492310414077038363615824012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12719323148492310414077038363615824012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12719323148492310414077038363615824012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14772782177290594656370782289792246067805449 : Int) * 3 ≤ (4 : Int) * 12719323148492310414077038363615824012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6558946062097457687195806585086557846583653 rfl
  have hBridge42 : (q11EdgeS003G001082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12719323148492310414077038363615824012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12719323148492310414077038363615824012499999 rfl
  have hInt45 : (2 : Int) * 12719323148492310414077038363615824012500000 ≤ (14772782177290594656370782289792246067805449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18879700234887163140958270142145090178416347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G001082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G001082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14772782177290594656370782289792246067805449 : Int) - (Nat.log2 6359661574246155207038519181807912006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G001082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G001082P05LogDown_exact : rdn (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK) = q11EdgeS003G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogArgument = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := rfl
  have hInt10 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12719323148492310414077038363615824012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14772782177290594656370782289792246067805449 : Int) * 1 * (12719323148492310414077038363615824012500000 : Int) = (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK) = N3.frac (14772782177290594656370782289792246067805449) (12719323148492310414077038363615824012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12719323148492310414077038363615824012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277021236814 : Int) * 12719323148492310414077038363615824012500000 ≤ (14772782177290594656370782289792246067805449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8472327648174196673178785291394301897551424 rfl
  have hInt18 : (14772782177290594656370782289792246067805449 : Int) * 1099511627776 < ((1277021236814 : Int)+1) * 12719323148492310414077038363615824012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246995500318113740898253072221522114948575 rfl
  have hBridge19 : (rdn (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK)) = N3.frac (1277021236814) 1099511627776 := root129_rdn_cert (1277021236814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P05LogDown = N3.frac (638510618407) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277021236814 : Int) * 549755813888 = (638510618407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK)) = q11EdgeS003G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P05LogUp_exact : rup (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK) = q11EdgeS003G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogArgument = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := rfl
  have hInt10 : (6359661574246155207038519181807912006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12719323148492310414077038363615824012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14772782177290594656370782289792246067805449 : Int) * 1 * (12719323148492310414077038363615824012500000 : Int) = (14772782177290594656370782289792246067805449 : Int) * 6359661574246155207038519181807912006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK) = N3.frac (14772782177290594656370782289792246067805449) (12719323148492310414077038363615824012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12719323148492310414077038363615824012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277021236815 : Int)-1) * 12719323148492310414077038363615824012500000 < (14772782177290594656370782289792246067805449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8472327648174196673178785291394301897551423 rfl
  have hInt18 : (14772782177290594656370782289792246067805449 : Int) * 1099511627776 ≤ (1277021236815 : Int) * 12719323148492310414077038363615824012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4246995500318113740898253072221522114948576 rfl
  have hBridge19 : (rup (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK)) = N3.frac (1277021236815) 1099511627776 := root129_rup_cert (1277021236815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G001082P05LogUp = N3.frac (1277021236815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277021236815 : Int) * 1099511627776 = (1277021236815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G001082P05LogArgument / pow2z q11EdgeS003G001082P05LogK)) = q11EdgeS003G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G001082P05LogY_exact : logCoordinate q11EdgeS003G001082P05LogDown = q11EdgeS003G001082P05LogY := by
  have hBridge1 : q11EdgeS003G001082P05LogDown = N3.frac (638510618407) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638510618407 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88754804519 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G001082P05LogDown - (1 : Rat)) = N3.frac (88754804519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638510618407 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188266432295 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G001082P05LogDown + (1 : Rat)) = N3.frac (1188266432295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88754804519 : Int) * 549755813888 * (1188266432295 : Int) = (88754804519 : Int) * 549755813888 * (1188266432295 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G001082P05LogDown - (1 : Rat)) / (q11EdgeS003G001082P05LogDown + (1 : Rat))) = N3.frac (88754804519) (1188266432295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G001082P05LogDown = ((q11EdgeS003G001082P05LogDown - (1 : Rat)) / (q11EdgeS003G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G001082P05LogDown = N3.frac (88754804519) (1188266432295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt23 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88754804519 : Int) * 1188266432295 = (88754804519 : Int) * 1188266432295 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G001082P05LogDown = q11EdgeS003G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G001082P05LogH0 : Rat := ((144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644 : Rat) / 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375)
def q11EdgeS003G001082P05LogH1 : Rat := ((34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829 : Rat) / 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375)
def q11EdgeS003G001082P05LogH2 : Rat := ((14508321671626640387624129441485870359418547628543842450663973070923253664 : Rat) / 72252427541021683442195610297574558813118037667592394612656642384445609375)
def q11EdgeS003G001082P05LogH3 : Rat := ((7342022863418332708378884327708441101816281509149 : Rat) / 51171103850432400344494875915589254929676291999375)
def q11EdgeS003G001082P05LogH4 : Rat := ((577875740490252560519612 : Rat) / 5177249418436655336212425)
def q11EdgeS003G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P05LogP1 : Rat := ((7877415325205902821361 : Rat) / 1411977114119087818967025)
def q11EdgeS003G001082P05LogP2 : Rat := ((62053672205788819705942153486494419877892321 : Rat) / 1993679370796067545889410749958022919338037350625)
def q11EdgeS003G001082P05LogP3 : Rat := ((488822548419184428248233299612016967452622902007460315004056668881 : Rat) / 2815029644455390263981647154450956836874728740295807582311297755238140625)
def q11EdgeS003G001082P05LogP4 : Rat := ((3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041 : Rat) / 3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625)
def q11EdgeS003G001082P05LogP5 : Rat := ((30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801 : Rat) / 5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625)
def q11EdgeS003G001082P05LogP6 : Rat := ((238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161 : Rat) / 7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625)
theorem q11EdgeS003G001082P05LogH6_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 6 0 = q11EdgeS003G001082P05LogH6 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G001082P05LogH5_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 5 1 = q11EdgeS003G001082P05LogH5 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411977114119087818967025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH6)) = q11EdgeS003G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 5 0 q11EdgeS003G001082P05LogH6 q11EdgeS003G001082P05LogH5 q11EdgeS003G001082P05LogH6_exact hBridge32
theorem q11EdgeS003G001082P05LogH4_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 4 2 = q11EdgeS003G001082P05LogH4 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH4 = N3.frac (577875740490252560519612) (5177249418436655336212425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15531748255309966008637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (1 : Int) * (15531748255309966008637275 : Int) = (7877415325205902821361 : Int) * 1411977114119087818967025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH5) = N3.frac (7877415325205902821361) (15531748255309966008637275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15531748255309966008637275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5177249418436655336212425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15531748255309966008637275 + (7877415325205902821361 : Int) * 9) * (5177249418436655336212425 : Int) = (577875740490252560519612 : Int) * 9 * 15531748255309966008637275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH5)) = N3.frac (577875740490252560519612) (5177249418436655336212425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5177249418436655336212425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5177249418436655336212425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (577875740490252560519612 : Int) * 5177249418436655336212425 = (577875740490252560519612 : Int) * 5177249418436655336212425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH5)) = q11EdgeS003G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 4 1 q11EdgeS003G001082P05LogH5 q11EdgeS003G001082P05LogH4 q11EdgeS003G001082P05LogH5_exact hBridge32
theorem q11EdgeS003G001082P05LogH3_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 3 3 = q11EdgeS003G001082P05LogH3 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH3 = N3.frac (7342022863418332708378884327708441101816281509149) (51171103850432400344494875915589254929676291999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH4 = N3.frac (577875740490252560519612) (5177249418436655336212425) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5177249418436655336212425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7310157692918914334927839416512750704239470285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (577875740490252560519612 : Int) * (7310157692918914334927839416512750704239470285625 : Int) = (4552167214202624778720701599384342510973031932 : Int) * 1411977114119087818967025 * 5177249418436655336212425 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH4) = N3.frac (4552167214202624778720701599384342510973031932) (7310157692918914334927839416512750704239470285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7310157692918914334927839416512750704239470285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51171103850432400344494875915589254929676291999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7310157692918914334927839416512750704239470285625 + (4552167214202624778720701599384342510973031932 : Int) * 7) * (51171103850432400344494875915589254929676291999375 : Int) = (7342022863418332708378884327708441101816281509149 : Int) * 7 * 7310157692918914334927839416512750704239470285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH4)) = N3.frac (7342022863418332708378884327708441101816281509149) (51171103850432400344494875915589254929676291999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51171103850432400344494875915589254929676291999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51171103850432400344494875915589254929676291999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7342022863418332708378884327708441101816281509149 : Int) * 51171103850432400344494875915589254929676291999375 = (7342022863418332708378884327708441101816281509149 : Int) * 51171103850432400344494875915589254929676291999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH4)) = q11EdgeS003G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 3 2 q11EdgeS003G001082P05LogH4 q11EdgeS003G001082P05LogH3 q11EdgeS003G001082P05LogH4_exact hBridge32
theorem q11EdgeS003G001082P05LogH2_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 2 4 = q11EdgeS003G001082P05LogH2 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH2 = N3.frac (14508321671626640387624129441485870359418547628543842450663973070923253664) (72252427541021683442195610297574558813118037667592394612656642384445609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH3 = N3.frac (7342022863418332708378884327708441101816281509149) (51171103850432400344494875915589254929676291999375) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51171103850432400344494875915589254929676291999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (7342022863418332708378884327708441101816281509149 : Int) * (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) = (57836163422303699185007381970958596794940095025363528132644594034131789 : Int) * 1411977114119087818967025 * 51171103850432400344494875915589254929676291999375 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH3) = N3.frac (57836163422303699185007381970958596794940095025363528132644594034131789) (72252427541021683442195610297574558813118037667592394612656642384445609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72252427541021683442195610297574558813118037667592394612656642384445609375 + (57836163422303699185007381970958596794940095025363528132644594034131789 : Int) * 5) * (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) = (14508321671626640387624129441485870359418547628543842450663973070923253664 : Int) * 5 * 72252427541021683442195610297574558813118037667592394612656642384445609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH3)) = N3.frac (14508321671626640387624129441485870359418547628543842450663973070923253664) (72252427541021683442195610297574558813118037667592394612656642384445609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14508321671626640387624129441485870359418547628543842450663973070923253664 : Int) * 72252427541021683442195610297574558813118037667592394612656642384445609375 = (14508321671626640387624129441485870359418547628543842450663973070923253664 : Int) * 72252427541021683442195610297574558813118037667592394612656642384445609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH3)) = q11EdgeS003G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 2 3 q11EdgeS003G001082P05LogH3 q11EdgeS003G001082P05LogH2 q11EdgeS003G001082P05LogH3_exact hBridge32
theorem q11EdgeS003G001082P05LogH1_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 1 5 = q11EdgeS003G001082P05LogH1 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH1 = N3.frac (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829) (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH2 = N3.frac (14508321671626640387624129441485870359418547628543842450663973070923253664) (72252427541021683442195610297574558813118037667592394612656642384445609375) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72252427541021683442195610297574558813118037667592394612656642384445609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (14508321671626640387624129441485870359418547628543842450663973070923253664 : Int) * (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) = (114288075479088619033135122640166044859850331045354634031436070870953742814716826082519480716704 : Int) * 1411977114119087818967025 * 72252427541021683442195610297574558813118037667592394612656642384445609375 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH2) = N3.frac (114288075479088619033135122640166044859850331045354634031436070870953742814716826082519480716704) (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 + (114288075479088619033135122640166044859850331045354634031436070870953742814716826082519480716704 : Int) * 3) * (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) = (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829 : Int) * 3 * 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH2)) = N3.frac (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829) (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829 : Int) * 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 = (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829 : Int) * 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH2)) = q11EdgeS003G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 1 4 q11EdgeS003G001082P05LogH2 q11EdgeS003G001082P05LogH1 q11EdgeS003G001082P05LogH2_exact hBridge32
theorem q11EdgeS003G001082P05LogH0_exact : hsum (q11EdgeS003G001082P05LogY ^ 2) 0 6 = q11EdgeS003G001082P05LogH0 := by
  have hBridge1 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt2 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge6 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge8 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G001082P05LogH0 = N3.frac (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644) (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G001082P05LogH1 = N3.frac (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829) (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375) := rfl
  have hInt19 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7877415325205902821361 : Int) * (34120546117969187688721876844677600892518306036581799731384413320950740456267409530071722532669829 : Int) * (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) = (268781712894085253689007014003799159037319676215819730749361091201746629081541893201085539485317710971891299286981417269 : Int) * 1411977114119087818967025 * 102018774127470297209066225166112304542975367116609335292058931750239360140358078111967609155859375 := rfl
  have hBridge23 : ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH1) = N3.frac (268781712894085253689007014003799159037319676215819730749361091201746629081541893201085539485317710971891299286981417269) (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 + (268781712894085253689007014003799159037319676215819730749361091201746629081541893201085539485317710971891299286981417269 : Int) * 1) * (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) = (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644 : Int) * 1 * 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH1)) = N3.frac (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644) (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644 : Int) * 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 = (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644 : Int) * 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G001082P05LogY ^ 2) * q11EdgeS003G001082P05LogH1)) = q11EdgeS003G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 0 5 q11EdgeS003G001082P05LogH1 q11EdgeS003G001082P05LogH0 q11EdgeS003G001082P05LogH1_exact hBridge32
theorem q11EdgeS003G001082P05LogP0_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P05LogP0 := by
  have hBridge1 : q11EdgeS003G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G001082P05LogP1_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P05LogP1 := by
  have hBridge1 : q11EdgeS003G001082P05LogP1 = N3.frac (7877415325205902821361) (1411977114119087818967025) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7877415325205902821361 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP0 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7877415325205902821361 : Int) * 1411977114119087818967025 = (7877415325205902821361 : Int) * 1411977114119087818967025 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP0 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 0 q11EdgeS003G001082P05LogP0 q11EdgeS003G001082P05LogP1 q11EdgeS003G001082P05LogP0_exact hBridge19
theorem q11EdgeS003G001082P05LogP2_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P05LogP2 := by
  have hBridge1 : q11EdgeS003G001082P05LogP2 = N3.frac (62053672205788819705942153486494419877892321) (1993679370796067545889410749958022919338037350625) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP1 = N3.frac (7877415325205902821361) (1411977114119087818967025) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1993679370796067545889410749958022919338037350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7877415325205902821361 : Int) * (7877415325205902821361 : Int) * (1993679370796067545889410749958022919338037350625 : Int) = (62053672205788819705942153486494419877892321 : Int) * 1411977114119087818967025 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP1 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (62053672205788819705942153486494419877892321) (1993679370796067545889410749958022919338037350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1993679370796067545889410749958022919338037350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1993679370796067545889410749958022919338037350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62053672205788819705942153486494419877892321 : Int) * 1993679370796067545889410749958022919338037350625 = (62053672205788819705942153486494419877892321 : Int) * 1993679370796067545889410749958022919338037350625 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP1 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 1 q11EdgeS003G001082P05LogP1 q11EdgeS003G001082P05LogP2 q11EdgeS003G001082P05LogP1_exact hBridge19
theorem q11EdgeS003G001082P05LogP3_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P05LogP3 := by
  have hBridge1 : q11EdgeS003G001082P05LogP3 = N3.frac (488822548419184428248233299612016967452622902007460315004056668881) (2815029644455390263981647154450956836874728740295807582311297755238140625) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP2 = N3.frac (62053672205788819705942153486494419877892321) (1993679370796067545889410749958022919338037350625) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (1993679370796067545889410749958022919338037350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2815029644455390263981647154450956836874728740295807582311297755238140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62053672205788819705942153486494419877892321 : Int) * (7877415325205902821361 : Int) * (2815029644455390263981647154450956836874728740295807582311297755238140625 : Int) = (488822548419184428248233299612016967452622902007460315004056668881 : Int) * 1993679370796067545889410749958022919338037350625 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP2 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (488822548419184428248233299612016967452622902007460315004056668881) (2815029644455390263981647154450956836874728740295807582311297755238140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2815029644455390263981647154450956836874728740295807582311297755238140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2815029644455390263981647154450956836874728740295807582311297755238140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (488822548419184428248233299612016967452622902007460315004056668881 : Int) * 2815029644455390263981647154450956836874728740295807582311297755238140625 = (488822548419184428248233299612016967452622902007460315004056668881 : Int) * 2815029644455390263981647154450956836874728740295807582311297755238140625 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP2 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 2 q11EdgeS003G001082P05LogP2 q11EdgeS003G001082P05LogP3 q11EdgeS003G001082P05LogP2_exact hBridge19
theorem q11EdgeS003G001082P05LogP4_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P05LogP4 := by
  have hBridge1 : q11EdgeS003G001082P05LogP4 = N3.frac (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041) (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP3 = N3.frac (488822548419184428248233299612016967452622902007460315004056668881) (2815029644455390263981647154450956836874728740295807582311297755238140625) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (2815029644455390263981647154450956836874728740295807582311297755238140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (488822548419184428248233299612016967452622902007460315004056668881 : Int) * (7877415325205902821361 : Int) * (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 : Int) = (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041 : Int) * 2815029644455390263981647154450956836874728740295807582311297755238140625 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP3 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041) (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041 : Int) * 3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 = (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041 : Int) * 3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP3 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 3 q11EdgeS003G001082P05LogP3 q11EdgeS003G001082P05LogP4 q11EdgeS003G001082P05LogP3_exact hBridge19
theorem q11EdgeS003G001082P05LogP5_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P05LogP5 := by
  have hBridge1 : q11EdgeS003G001082P05LogP5 = N3.frac (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801) (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP4 = N3.frac (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041) (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3850658234223487880948380002813927916825182579977839514365222950141217069607925270767041 : Int) * (7877415325205902821361 : Int) * (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 : Int) = (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801 : Int) * 3974757433537803787366216564913466410765274043504259816573724613645689356117847199167569187890625 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP4 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801) (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801 : Int) * 5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 = (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801 : Int) * 5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP4 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 4 q11EdgeS003G001082P05LogP4 q11EdgeS003G001082P05LogP5 q11EdgeS003G001082P05LogP4_exact hBridge19
theorem q11EdgeS003G001082P05LogP6_exact : (q11EdgeS003G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P05LogP6 := by
  have hBridge1 : q11EdgeS003G001082P05LogP6 = N3.frac (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161) (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625) := rfl
  have hBridge2 : q11EdgeS003G001082P05LogP5 = N3.frac (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801) (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625) := rfl
  have hBridge3 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hInt4 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge8 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge10 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge9.trans hBridge8
  have hInt11 : (5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30333234186402404302858126689791241618425759478621257585882551099349203752694926697401667817639908598469562801 : Int) * (7877415325205902821361 : Int) * (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 : Int) = (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161 : Int) * 5612266530330100195266607007141983367517105822726028274395185555386757425085960347210229667719266853881195147826181640625 * 1411977114119087818967025 := rfl
  have hBridge15 : (q11EdgeS003G001082P05LogP5 * (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161) (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161 : Int) * 7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 = (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161 : Int) * 7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 := rfl
  have hBridge19 : (q11EdgeS003G001082P05LogP5 * (q11EdgeS003G001082P05LogY ^ 2)) = q11EdgeS003G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05LogY ^ 2) 5 q11EdgeS003G001082P05LogP5 q11EdgeS003G001082P05LogP6 q11EdgeS003G001082P05LogP5_exact hBridge19
def q11EdgeS003G001082P05LogPositive : QI := ⟨((926680803745 : Rat) / 1099511627776), ((463340401873 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P05LogPositive_exact : logPos q11EdgeS003G001082P05LogArgument q11EdgeS003G001082P05LogK = q11EdgeS003G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G001082P05LogArgument q11EdgeS003G001082P05LogK q11EdgeS003G001082P05LogDown q11EdgeS003G001082P05LogUp q11EdgeS003G001082P05LogY q11EdgeS003G001082P05LogH0 q11EdgeS003G001082P05LogP6 q11EdgeS003G001082P05LogPositive
    q11EdgeS003G001082P05LogDown_exact q11EdgeS003G001082P05LogUp_exact q11EdgeS003G001082P05LogY_exact q11EdgeS003G001082P05LogH0_exact q11EdgeS003G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05LogDown = N3.frac (638510618407) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G001082P05LogUp = N3.frac (1277021236815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G001082P05LogY = N3.frac (88754804519) (1188266432295) := rfl
  have hBridge7 : q11EdgeS003G001082P05LogH0 = N3.frac (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644) (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375) := rfl
  have hBridge8 : q11EdgeS003G001082P05LogP6 = N3.frac (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161) (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638510618407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638510618406 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188266432295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188266432294 rfl
  have hInt15 : (0 : Int) * 1188266432295 ≤ (88754804519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88754804519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G001082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88754804519 : Int) * (144316955991366656932198586863981372258643035792850545440225790346128520539621190804930313677613166960589233426825643526644 : Int) * (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) = (12808823217790873487671821814000707936873232149995170338329766821392914188944755184201590251873908620087606789853970481903665988104236 : Int) * 1188266432295 * 144048174278472571678509579849977573099605716116634725709476429254926773910539648911729228138127849249617342127538662109375 := rfl
  have hBridge21 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0) = N3.frac (12808823217790873487671821814000707936873232149995170338329766821392914188944755184201590251873908620087606789853970481903665988104236) (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12808823217790873487671821814000707936873232149995170338329766821392914188944755184201590251873908620087606789853970481903665988104236 : Int) * (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) = (25617646435581746975343643628001415873746464299990340676659533642785828377889510368403180503747817240175213579707940963807331976208472 : Int) * 1 * 171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) = N3.frac (25617646435581746975343643628001415873746464299990340676659533642785828377889510368403180503747817240175213579707940963807331976208472) (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9416288890125390725862208705111495896196894672325965245579370678694355364132465946455255414815264271241499999626691349400799658089840039821372748021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88754804519 : Int) * (238947483843025904772164740915385342377300072376996212057771016979392156202562778879512270061342006636702378379422371592410073792161 : Int) * (9416288890125390725862208705111495896196894672325965245579370678694355364132465946455255414815264271241499999626691349400799658089840039821372748021240234375 : Int) = (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 1188266432295 * 7924391899162640921602024715984654361574544281716673691639680973215146312434076892519002616680968817707554494313075717330742808930304707275390625 := rfl
  have hBridge31 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) = N3.frac (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559) (9416288890125390725862208705111495896196894672325965245579370678694355364132465946455255414815264271241499999626691349400799658089840039821372748021240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188266432295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88754804519 : Int) * (88754804519 : Int) * (1411977114119087818967025 : Int) = (7877415325205902821361 : Int) * 1188266432295 * 1188266432295 := rfl
  have hBridge36 : (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) = N3.frac (7877415325205902821361) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G001082P05LogY ^ 2) = (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogY) := pow_two q11EdgeS003G001082P05LogY
  have hBridge38 : (q11EdgeS003G001082P05LogY ^ 2) = N3.frac (7877415325205902821361) (1411977114119087818967025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411977114119087818967025 - (7877415325205902821361 : Int) * 1) * (1411977114119087818967025 : Int) = (1404099698793881916145664 : Int) * 1 * 1411977114119087818967025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2)) = N3.frac (1404099698793881916145664) (1411977114119087818967025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9416288890125390725862208705111495896196894672325965245579370678694355364132465946455255414815264271241499999626691349400799658089840039821372748021240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411977114119087818967025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9363755447714805208790406893670852284328258770473217237888525316726525795810718840493559137228970694359930421598830109227391971045645324786021171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404099698793881916145664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 1411977114119087818967025 * (9363755447714805208790406893670852284328258770473217237888525316726525795810718840493559137228970694359930421598830109227391971045645324786021171200000000000 : Int) = (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 9416288890125390725862208705111495896196894672325965245579370678694355364132465946455255414815264271241499999626691349400799658089840039821372748021240234375 * (1404099698793881916145664 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))) = N3.frac (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559) (9363755447714805208790406893670852284328258770473217237888525316726525795810718840493559137228970694359930421598830109227391971045645324786021171200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9363755447714805208790406893670852284328258770473217237888525316726525795810718840493559137228970694359930421598830109227391971045645324786021171200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * (4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 : Int) = (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 1 * 9363755447714805208790406893670852284328258770473217237888525316726525795810718840493559137228970694359930421598830109227391971045645324786021171200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2)))) = N3.frac (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559) (4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277021236815 : Int) * 549755813888 - (638510618407 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277021236814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638510618407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277021236814 : Int) = (1 : Int) * 1099511627776 * (638510618407 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) / q11EdgeS003G001082P05LogDown) = N3.frac (1) (1277021236814) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((25617646435581746975343643628001415873746464299990340676659533642785828377889510368403180503747817240175213579707940963807331976208472 : Int) * 4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 - (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625) * (360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000 : Int) = (53954594466011107436955453077173430780210287146611077601415807862007665802425339083595448451231634445231662667411993461027741146070914275787952817338776980069 : Int) * 171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 * 4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) = N3.frac (53954594466011107436955453077173430780210287146611077601415807862007665802425339083595448451231634445231662667411993461027741146070914275787952817338776980069) (360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((53954594466011107436955453077173430780210287146611077601415807862007665802425339083595448451231634445231662667411993461027741146070914275787952817338776980069 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000) * (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Int) = (2967161435111429820904149513721700918166868229469771632642465588164128022928777995241697247903588055234639406830718834489080147817068758254729393765320322568252188221 : Int) * 360504584737020000538430665406327812946637962663218863658708224693971243138712675359002026783315371732857321231554959205254590885257345004261815091200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogK : Rat) * L2.lo)) = N3.frac (2967161435111429820904149513721700918166868229469771632642465588164128022928777995241697247903588055234639406830718834489080147817068758254729393765320322568252188221) (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((25617646435581746975343643628001415873746464299990340676659533642785828377889510368403180503747817240175213579707940963807331976208472 : Int) * 4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 + (21207737218794675059506590812409307182255154666824850473590937346869780675200372806276533383356345937843720243848004602819734843509614589575559 : Int) * 171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625) * (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) = (10790918893202874685697429491426518959039079635983428979046899777796119761355351405963885861728760206274539908937284278789058747755949702990770659597114323231 : Int) * 171167610128488988570436238171312272122831048961102127620505469263147802686151034110482369298767304888424392023850770894384530322265625 * 4681877723857402604395203446835426142164129385236608618944262658363262897905359420246779568614485347179965210799415054613695985522822662393010585600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) = N3.frac (10790918893202874685697429491426518959039079635983428979046899777796119761355351405963885861728760206274539908937284278789058747755949702990770659597114323231) (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277021236814 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10790918893202874685697429491426518959039079635983428979046899777796119761355351405963885861728760206274539908937284278789058747755949702990770659597114323231 : Int) * 1277021236814 + (1 : Int) * 72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000) * (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) = (10790918893259334918987900293126830621277726910543762689143896264010219418786981718710224138358860857302210951057720274389272941392488856484462911757114323231 : Int) * 72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 * 1277021236814 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) / q11EdgeS003G001082P05LogDown)) = N3.frac (10790918893259334918987900293126830621277726910543762689143896264010219418786981718710224138358860857302210951057720274389272941392488856484462911757114323231) (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10790918893259334918987900293126830621277726910543762689143896264010219418786981718710224138358860857302210951057720274389272941392488856484462911757114323231 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000) * (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Int) = (2967161435114218562684858038850585120576211765324401160545300660631966403350343207494135172549109368873686224356694647796223515806552009874256897010750517696086776259 : Int) * 72100916947404000107686133081265562589327592532643772731741644938794248627742535071800405356663074346571464246310991841050918177051469000852363018240000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) / q11EdgeS003G001082P05LogDown)) + ((q11EdgeS003G001082P05LogK : Rat) * L2.hi)) = N3.frac (2967161435114218562684858038850585120576211765324401160545300660631966403350343207494135172549109368873686224356694647796223515806552009874256897010750517696086776259) (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (926680803745 : Int) * 3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 ≤ (2967161435111429820904149513721700918166868229469771632642465588164128022928777995241697247903588055234639406830718834489080147817068758254729393765320322568252188221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384605888651949337731061202187798809601477325568651589295014523141030729337365382013021422597205962875840508156656794156460148052052011900755045072352330145643626496 rfl
  have hInt114 : (2967161435111429820904149513721700918166868229469771632642465588164128022928777995241697247903588055234639406830718834489080147817068758254729393765320322568252188221 : Int) * 1099511627776 < ((926680803745 : Int)+1) * 3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3135946696670511605027050764670871238705534028564345126122057983636032191939125588289732745208608214202844269495247104332354216061789247906489242927647669854356373503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogK : Rat) * L2.lo))) = N3.frac (926680803745) 1099511627776 := root129_rdn_cert (926680803745 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((926680803746 : Int)-1) * 3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 < (2967161435114218562684858038850585120576211765324401160545300660631966403350343207494135172549109368873686224356694647796223515806552009874256897010750517696086776259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3450859903405720636790730787896570988708608855449253683670913588543726346750327333405388769967402413933952160299343180876162585328125333284831723459064629881401769983 rfl
  have hInt118 : (2967161435114218562684858038850585120576211765324401160545300660631966403350343207494135172549109368873686224356694647796223515806552009874256897010750517696086776259 : Int) * 1099511627776 ≤ (926680803746 : Int) * 3520552585322460942758111966858670048307011354132996715417072506777062921276490970302754167805814177078684777651903898488814364113841259807244288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69692681916740305967381178962099059598402498683743031746158918233336574526163636897365397838411763144732617352560717612651778785715926522412564540935370118598230016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) / q11EdgeS003G001082P05LogDown)) + ((q11EdgeS003G001082P05LogK : Rat) * L2.hi))) = N3.frac (926680803746) 1099511627776 := root129_rup_cert (926680803746 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G001082P05LogPositive.lo = N3.frac (926680803745) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G001082P05LogPositive.hi = N3.frac (463340401873) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (926680803745 : Int) * 1099511627776 = (926680803745 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogK : Rat) * L2.lo))) = q11EdgeS003G001082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (926680803746 : Int) * 549755813888 = (463340401873 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G001082P05LogY * q11EdgeS003G001082P05LogP6) / ((1 : Rat) - (q11EdgeS003G001082P05LogY ^ 2))))) + ((q11EdgeS003G001082P05LogUp - q11EdgeS003G001082P05LogDown) / q11EdgeS003G001082P05LogDown)) + ((q11EdgeS003G001082P05LogK : Rat) * L2.hi))) = q11EdgeS003G001082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G001082P05LogValue : QI := ⟨((926680803745 : Rat) / 1099511627776), ((463340401873 : Rat) / 549755813888)⟩
theorem q11EdgeS003G001082P05LogValue_exact : logI q11EdgeS003G001082P05LogArgument = q11EdgeS003G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G001082P05LogArgument q11EdgeS003G001082P05LogK q11EdgeS003G001082P05LogPositive q11EdgeS003G001082P05LogValue q11EdgeS003G001082P05LogK_exact q11EdgeS003G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05LogArgument = N3.frac (14772782177290594656370782289792246067805449) (6359661574246155207038519181807912006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6359661574246155207038519181807912006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6359661574246155207038519181807912006249999 rfl
  have hInt7 : (0 : Int) * 6359661574246155207038519181807912006250000 < (14772782177290594656370782289792246067805449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14772782177290594656370782289792246067805448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P05LogPositive.lo = N3.frac (926680803745) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G001082P05LogPositive.hi = N3.frac (463340401873) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G001082P05LogValue.lo = N3.frac (926680803745) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G001082P05LogValue.hi = N3.frac (463340401873) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (926680803745 : Int) * 1099511627776 = (926680803745 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G001082P05LogPositive.lo = q11EdgeS003G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463340401873 : Int) * 549755813888 = (463340401873 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G001082P05LogPositive.hi = q11EdgeS003G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G001082P05AtanMagnitude : Rat := ((3806112764579690528893 : Rat) / 535058688925000000000)
def q11EdgeS003G001082P05AtanReduced : Rat := ((535058688925000000000 : Rat) / 3806112764579690528893)
def q11EdgeS003G001082P05AtanRatio : Rat := ((-1665878008879690528893 : Rat) / 15759509747243762115572)
def q11EdgeS003G001082P05AtanDown : Rat := ((-116225204375 : Rat) / 1099511627776)
def q11EdgeS003G001082P05AtanUp : Rat := ((-58112602187 : Rat) / 549755813888)
def q11EdgeS003G001082P05AtanIndex : Nat := 1
theorem q11EdgeS003G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G001082P05AtanArgument = q11EdgeS003G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G001082P05AtanArgument = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt5 : (0 : Int) * 535058688925000000000 ≤ (3806112764579690528893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3806112764579690528893 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G001082P05AtanMagnitude = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hInt8 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3806112764579690528893 : Int) * 535058688925000000000 = (3806112764579690528893 : Int) * 535058688925000000000 := rfl
  have hBridge11 : q11EdgeS003G001082P05AtanArgument = q11EdgeS003G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G001082P05AtanMagnitude = q11EdgeS003G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G001082P05AtanMagnitude = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt5 : (1 : Int) * 535058688925000000000 < (3806112764579690528893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3271054075654690528892 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (535058688925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 535058688925000000000 * (3806112764579690528893 : Int) = (535058688925000000000 : Int) * 1 * (3806112764579690528893 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G001082P05AtanMagnitude) = N3.frac (535058688925000000000) (3806112764579690528893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G001082P05AtanReduced = N3.frac (535058688925000000000) (3806112764579690528893) := rfl
  have hInt14 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (535058688925000000000 : Int) * 3806112764579690528893 = (535058688925000000000 : Int) * 3806112764579690528893 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G001082P05AtanMagnitude) = q11EdgeS003G001082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G001082P05AtanIndex_exact : atIdx q11EdgeS003G001082P05AtanReduced = q11EdgeS003G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G001082P05AtanReduced = N3.frac (535058688925000000000) (3806112764579690528893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3806112764579690528893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3806112764579690528892 rfl
  have hInt12 : (1 : Int) * 3806112764579690528893 ≤ (535058688925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474356746820309471107 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G001082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3806112764579690528893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3806112764579690528892 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (535058688925000000000 : Int) * 8 < (3 : Int) * 3806112764579690528893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7137868782339071586678 rfl
  have hBridge25 : q11EdgeS003G001082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G001082P05AtanIndex]
theorem q11EdgeS003G001082P05AtanRatio_exact : (q11EdgeS003G001082P05AtanReduced - (q11EdgeS003G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G001082P05AtanReduced * ((q11EdgeS003G001082P05AtanIndex : Rat) / 4)) = q11EdgeS003G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G001082P05AtanReduced = N3.frac (535058688925000000000) (3806112764579690528893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G001082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G001082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G001082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15224451058318762115572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((535058688925000000000 : Int) * 4 - (1 : Int) * 3806112764579690528893) * (15224451058318762115572 : Int) = (-1665878008879690528893 : Int) * 3806112764579690528893 * 4 := rfl
  have hBridge16 : (q11EdgeS003G001082P05AtanReduced - ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1665878008879690528893) (15224451058318762115572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (535058688925000000000 : Int) * (1 : Int) * (3806112764579690528893 : Int) = (133764672231250000000 : Int) * 3806112764579690528893 * 4 := rfl
  have hBridge22 : (q11EdgeS003G001082P05AtanReduced * ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (133764672231250000000) (3806112764579690528893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3806112764579690528893 + (133764672231250000000 : Int) * 1) * (3806112764579690528893 : Int) = (3939877436810940528893 : Int) * 1 * 3806112764579690528893 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G001082P05AtanReduced * ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3939877436810940528893) (3806112764579690528893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15224451058318762115572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3806112764579690528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15759509747243762115572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3939877436810940528893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1665878008879690528893 : Int) * 3806112764579690528893 * (15759509747243762115572 : Int) = (-1665878008879690528893 : Int) * 15224451058318762115572 * (3939877436810940528893 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G001082P05AtanReduced - ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P05AtanReduced * ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1665878008879690528893) (15759509747243762115572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G001082P05AtanRatio = N3.frac (-1665878008879690528893) (15759509747243762115572) := rfl
  have hInt35 : (15759509747243762115572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15759509747243762115572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1665878008879690528893 : Int) * 15759509747243762115572 = (-1665878008879690528893 : Int) * 15759509747243762115572 := rfl
  have hBridge38 : ((q11EdgeS003G001082P05AtanReduced - ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G001082P05AtanReduced * ((q11EdgeS003G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G001082P05AtanDown_exact : rdn q11EdgeS003G001082P05AtanRatio = q11EdgeS003G001082P05AtanDown := by
  have hBridge1 : q11EdgeS003G001082P05AtanRatio = N3.frac (-1665878008879690528893) (15759509747243762115572) := rfl
  have hInt2 : 0 < (15759509747243762115572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-116225204375 : Int) * 15759509747243762115572 ≤ (-1665878008879690528893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3660529255965280695532 rfl
  have hInt4 : (-1665878008879690528893 : Int) * 1099511627776 < ((-116225204375 : Int)+1) * 15759509747243762115572 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12098980491278481420039 rfl
  have hBridge5 : (rdn q11EdgeS003G001082P05AtanRatio) = N3.frac (-116225204375) 1099511627776 := root129_rdn_cert (-116225204375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116225204375 : Int) * 1099511627776 = (-116225204375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G001082P05AtanRatio) = q11EdgeS003G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G001082P05AtanUp_exact : rup q11EdgeS003G001082P05AtanRatio = q11EdgeS003G001082P05AtanUp := by
  have hBridge1 : q11EdgeS003G001082P05AtanRatio = N3.frac (-1665878008879690528893) (15759509747243762115572) := rfl
  have hInt2 : 0 < (15759509747243762115572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-116225204374 : Int)-1) * 15759509747243762115572 < (-1665878008879690528893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3660529255965280695531 rfl
  have hInt4 : (-1665878008879690528893 : Int) * 1099511627776 ≤ (-116225204374 : Int) * 15759509747243762115572 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12098980491278481420040 rfl
  have hBridge5 : (rup q11EdgeS003G001082P05AtanRatio) = N3.frac (-116225204374) 1099511627776 := root129_rup_cert (-116225204374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G001082P05AtanUp = N3.frac (-58112602187) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116225204374 : Int) * 549755813888 = (-58112602187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G001082P05AtanRatio) = q11EdgeS003G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G001082P05AtanH0 : Rat := ((254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599 : Rat) / (99 * 2 ^ 400))
def q11EdgeS003G001082P05AtanH1 : Rat := ((70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633 : Rat) / (99 * 2 ^ 320))
def q11EdgeS003G001082P05AtanH2 : Rat := ((173533811661125146107696210986533773656977643834579876789578809349545529699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G001082P05AtanH3 : Rat := ((143442707125125407726858299856968532138917621363999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G001082P05AtanH4 : Rat := ((13176609332572826249502311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G001082P05AtanP1 : Rat := ((13508298132010519140625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G001082P05AtanP2 : Rat := ((182474118423278880799309976277319488525390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G001082P05AtanP3 : Rat := ((2464914793037444361728486993256599714858156151955664157867431640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G001082P05AtanP4 : Rat := ((33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G001082P05AtanP5 : Rat := ((449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G001082P05AtanP6 : Rat := ((6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G001082P05AtanH6_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 6 0 = q11EdgeS003G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G001082P05AtanH5_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 5 1 = q11EdgeS003G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13508298132010519140625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH6)) = q11EdgeS003G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 5 0 q11EdgeS003G001082P05AtanH6 q11EdgeS003G001082P05AtanH5 q11EdgeS003G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78bf21e87168788e : q11EdgeS003G001082P05AtanH4 = N3.frac (13176609332572826249502311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanH4_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 4 2 = q11EdgeS003G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH4 = N3.frac (13176609332572826249502311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78bf21e87168788e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13508298132010519140625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13508298132010519140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH5) = N3.frac (-13508298132010519140625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13508298132010519140625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13176609332572826249502311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH5)) = N3.frac (13176609332572826249502311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13176609332572826249502311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13176609332572826249502311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH5)) = q11EdgeS003G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 4 1 q11EdgeS003G001082P05AtanH5 q11EdgeS003G001082P05AtanH4 q11EdgeS003G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c71e63ebbdde1b2 : q11EdgeS003G001082P05AtanH3 = N3.frac (143442707125125407726858299856968532138917621363999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanH3_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 3 3 = q11EdgeS003G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH3 = N3.frac (143442707125125407726858299856968532138917621363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c71e63ebbdde1b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH4 = N3.frac (13176609332572826249502311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78bf21e87168788e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13508298132010519140625 : Int) * (13176609332572826249502311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-177993567233425882186642654563355258145671484375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH4) = N3.frac (-177993567233425882186642654563355258145671484375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-177993567233425882186642654563355258145671484375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143442707125125407726858299856968532138917621363999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH4)) = N3.frac (143442707125125407726858299856968532138917621363999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143442707125125407726858299856968532138917621363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143442707125125407726858299856968532138917621363999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH4)) = q11EdgeS003G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 3 2 q11EdgeS003G001082P05AtanH4 q11EdgeS003G001082P05AtanH3 q11EdgeS003G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dfd14d7441bdea01 : q11EdgeS003G001082P05AtanH2 = N3.frac (173533811661125146107696210986533773656977643834579876789578809349545529699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanH2_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 2 4 = q11EdgeS003G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH2 = N3.frac (173533811661125146107696210986533773656977643834579876789578809349545529699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dfd14d7441bdea01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH3 = N3.frac (143442707125125407726858299856968532138917621363999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c71e63ebbdde1b2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13508298132010519140625 : Int) * (143442707125125407726858299856968532138917621363999 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-276809550386980504210048317403031881988652391221280012892040915684765625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH3) = N3.frac (-276809550386980504210048317403031881988652391221280012892040915684765625) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-276809550386980504210048317403031881988652391221280012892040915684765625 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173533811661125146107696210986533773656977643834579876789578809349545529699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH3)) = N3.frac (173533811661125146107696210986533773656977643834579876789578809349545529699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173533811661125146107696210986533773656977643834579876789578809349545529699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173533811661125146107696210986533773656977643834579876789578809349545529699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH3)) = q11EdgeS003G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 2 3 q11EdgeS003G001082P05AtanH3 q11EdgeS003G001082P05AtanH2 q11EdgeS003G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93e6fe645bdd968b : q11EdgeS003G001082P05AtanH1 = N3.frac (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanH1_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 1 5 = q11EdgeS003G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH1 = N3.frac (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93e6fe645bdd968b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH2 = N3.frac (173533811661125146107696210986533773656977643834579876789578809349545529699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dfd14d7441bdea01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13508298132010519140625 : Int) * (173533811661125146107696210986533773656977643834579876789578809349545529699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-468829292780528410950575087590100515936721786744565266997886939472998953382404031294948778984375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH2) = N3.frac (-468829292780528410950575087590100515936721786744565266997886939472998953382404031294948778984375) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-468829292780528410950575087590100515936721786744565266997886939472998953382404031294948778984375 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH2)) = N3.frac (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH2)) = q11EdgeS003G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 1 4 q11EdgeS003G001082P05AtanH2 q11EdgeS003G001082P05AtanH1 q11EdgeS003G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76fc4f4804fa29b5 : q11EdgeS003G001082P05AtanH0 = N3.frac (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanH0_exact : hsum (-q11EdgeS003G001082P05AtanDown ^ 2) 0 6 = q11EdgeS003G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge8 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (-13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G001082P05AtanH0 = N3.frac (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76fc4f4804fa29b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G001082P05AtanH1 = N3.frac (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93e6fe645bdd968b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13508298132010519140625 : Int) * (70018742892609504308085141216005119265952527451024976141254486118660251997378734119462800089922633 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-945834053821961780653225544234146452007627879117637858105084047497735338202234720629822371333778450122023714821897265625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH1) = N3.frac (-945834053821961780653225544234146452007627879117637858105084047497735338202234720629822371333778450122023714821897265625) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-945834053821961780653225544234146452007627879117637858105084047497735338202234720629822371333778450122023714821897265625 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH1)) = N3.frac (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G001082P05AtanDown ^ 2)) * q11EdgeS003G001082P05AtanH1)) = q11EdgeS003G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G001082P05AtanDown ^ 2) 0 5 q11EdgeS003G001082P05AtanH1 q11EdgeS003G001082P05AtanH0 q11EdgeS003G001082P05AtanH1_exact hBridge33
theorem q11EdgeS003G001082P05AtanP0_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_388075eeba6adf62 : q11EdgeS003G001082P05AtanP1 = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP1_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP1 = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_388075eeba6adf62
  have hBridge2 : q11EdgeS003G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP0 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13508298132010519140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13508298132010519140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP0 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 0 q11EdgeS003G001082P05AtanP0 q11EdgeS003G001082P05AtanP1 q11EdgeS003G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca7a3fdcf2ca5fe0 : q11EdgeS003G001082P05AtanP2 = N3.frac (182474118423278880799309976277319488525390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP2_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP2 = N3.frac (182474118423278880799309976277319488525390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca7a3fdcf2ca5fe0
  have hBridge2 : q11EdgeS003G001082P05AtanP1 = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_388075eeba6adf62
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13508298132010519140625 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (182474118423278880799309976277319488525390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP1 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (182474118423278880799309976277319488525390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182474118423278880799309976277319488525390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (182474118423278880799309976277319488525390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP1 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 1 q11EdgeS003G001082P05AtanP1 q11EdgeS003G001082P05AtanP2 q11EdgeS003G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3c13a90f0436f82f : q11EdgeS003G001082P05AtanP3 = N3.frac (2464914793037444361728486993256599714858156151955664157867431640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP3_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP3 = N3.frac (2464914793037444361728486993256599714858156151955664157867431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c13a90f0436f82f
  have hBridge2 : q11EdgeS003G001082P05AtanP2 = N3.frac (182474118423278880799309976277319488525390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca7a3fdcf2ca5fe0
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182474118423278880799309976277319488525390625 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2464914793037444361728486993256599714858156151955664157867431640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP2 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (2464914793037444361728486993256599714858156151955664157867431640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2464914793037444361728486993256599714858156151955664157867431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2464914793037444361728486993256599714858156151955664157867431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP2 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 2 q11EdgeS003G001082P05AtanP2 q11EdgeS003G001082P05AtanP3 q11EdgeS003G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7801ba4c3287f129 : q11EdgeS003G001082P05AtanP4 = N3.frac (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP4_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP4 = N3.frac (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7801ba4c3287f129
  have hBridge2 : q11EdgeS003G001082P05AtanP3 = N3.frac (2464914793037444361728486993256599714858156151955664157867431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c13a90f0436f82f
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2464914793037444361728486993256599714858156151955664157867431640625 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP3 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP3 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 3 q11EdgeS003G001082P05AtanP3 q11EdgeS003G001082P05AtanP4 q11EdgeS003G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_03dc0c4a5f7e04b8 : q11EdgeS003G001082P05AtanP5 = N3.frac (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP5_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP5 = N3.frac (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03dc0c4a5f7e04b8
  have hBridge2 : q11EdgeS003G001082P05AtanP4 = N3.frac (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7801ba4c3287f129
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33296803894352805062927456790326057847640712991536934137030610434734262526035308837890625 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP4 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP4 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 4 q11EdgeS003G001082P05AtanP4 q11EdgeS003G001082P05AtanP5 q11EdgeS003G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_445c3d10a26ff3ec : q11EdgeS003G001082P05AtanP6 = N3.frac (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanP6_exact : (q11EdgeS003G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G001082P05AtanP6 = N3.frac (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_445c3d10a26ff3ec
  have hBridge2 : q11EdgeS003G001082P05AtanP5 = N3.frac (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03dc0c4a5f7e04b8
  have hBridge3 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116225204375 : Int) * (-116225204375 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13508298132010519140625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G001082P05AtanDown ^ 2) = (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanDown) := pow_two q11EdgeS003G001082P05AtanDown
  have hBridge10 : (q11EdgeS003G001082P05AtanDown ^ 2) = N3.frac (13508298132010519140625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (449783153848006575743030851812092348786360034852827716696690868407409334407932925832938053645193576812744140625 : Int) * (13508298132010519140625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G001082P05AtanP5 * (q11EdgeS003G001082P05AtanDown ^ 2)) = N3.frac (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G001082P05AtanP5 * (q11EdgeS003G001082P05AtanDown ^ 2)) = q11EdgeS003G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G001082P05AtanDown ^ 2) 5 q11EdgeS003G001082P05AtanP5 q11EdgeS003G001082P05AtanP6 q11EdgeS003G001082P05AtanP5_exact hBridge19
def q11EdgeS003G001082P05AtanSeries : QI := ⟨((-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125 : Rat) / (1287 * 2 ^ 520)), ((-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G001082P05AtanShifted : QI := ⟨((294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807 : Rat) / (613689422607421875 * 2 ^ 520)), ((294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G001082P05AtanPositive : QI := ⟨((3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Rat) / (613689422607421875 * 2 ^ 520)), ((3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G001082P05AtanValue : QI := ⟨((786773564335 : Rat) / 549755813888), ((49173347771 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_ddaa6f9f2bcebb48 : q11EdgeS003G001082P05AtanSeries.lo = N3.frac (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93980994e2339c21 : q11EdgeS003G001082P05AtanSeries.hi = N3.frac (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanSeries_exact : atser q11EdgeS003G001082P05AtanRatio = q11EdgeS003G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G001082P05AtanRatio q11EdgeS003G001082P05AtanDown q11EdgeS003G001082P05AtanUp q11EdgeS003G001082P05AtanH0 q11EdgeS003G001082P05AtanP6 q11EdgeS003G001082P05AtanSeries
    q11EdgeS003G001082P05AtanDown_exact q11EdgeS003G001082P05AtanUp_exact q11EdgeS003G001082P05AtanH0_exact q11EdgeS003G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05AtanDown = N3.frac (-116225204375) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G001082P05AtanUp = N3.frac (-58112602187) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G001082P05AtanH0 = N3.frac (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76fc4f4804fa29b5
  have hBridge7 : q11EdgeS003G001082P05AtanP6 = N3.frac (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_445c3d10a26ff3ec
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-116225204375 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116225204374 rfl
  have hBridge11 : q11EdgeS003G001082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-116225204375 : Int) * (254696903876781988595282772484064029106633245610975489912130192250026379241465043547705067603399866862032390310480104578599 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-29602199706758716441805659392876968213504397639305198058153082385867357026480532160750296544428340970887504491705319859019042026170625 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) = N3.frac (-29602199706758716441805659392876968213504397639305198058153082385867357026480532160750296544428340970887504491705319859019042026170625) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G001082P05AtanDown) = N3.frac (116225204375) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-116225204375) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (116225204375 : Int) * (6075804936934827171279383358597821545516204661374277809660231264220095478658974576590946351689488555081197773688472807407379150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) = N3.frac (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat)) = N3.frac (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-29602199706758716441805659392876968213504397639305198058153082385867357026480532160750296544428340970887504491705319859019042026170625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) - (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat))) = N3.frac (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-29602199706758716441805659392876968213504397639305198058153082385867357026480532160750296544428340970887504491705319859019042026170625 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (706161670537884274037249461077005722557399251642553106795787727993745221989152771092211830499771433853535655966737749622552655637264251708984375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-465229226057489906900282189614279695593386651717541701598610418210045676028593467998628868853184578402910742480469172293442176485635177389890478272009435186875 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) + (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat))) = N3.frac (-465229226057489906900282189614279695593386651717541701598610418210045676028593467998628868853184578402910742480469172293442176485635177389890478272009435186875) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58112602187 : Int) * 1099511627776 - (-116225204375 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G001082P05AtanUp - q11EdgeS003G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-465229226057489906900282189614279695593386651717541701598610418210045676028593467998628868853184578402910742480469172293442176485635177389890478272009435186875 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) + (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P05AtanUp - q11EdgeS003G001082P05AtanDown)) = N3.frac (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G001082P05AtanSeries.lo = N3.frac (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddaa6f9f2bcebb48
  have hBridge53 : q11EdgeS003G001082P05AtanSeries.hi = N3.frac (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93980994e2339c21
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) - (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat))) = q11EdgeS003G001082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G001082P05AtanDown * q11EdgeS003G001082P05AtanH0) + (((-q11EdgeS003G001082P05AtanDown) * q11EdgeS003G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G001082P05AtanUp - q11EdgeS003G001082P05AtanDown)) = q11EdgeS003G001082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8daa4da56fc1d8cb : q11EdgeS003G001082P05AtanShifted.lo = N3.frac (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4727b55cbeef26e1 : q11EdgeS003G001082P05AtanShifted.hi = N3.frac (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanShifted_exact : atanS q11EdgeS003G001082P05AtanReduced = q11EdgeS003G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G001082P05AtanReduced q11EdgeS003G001082P05AtanRatio q11EdgeS003G001082P05AtanIndex q11EdgeS003G001082P05AtanSeries q11EdgeS003G001082P05AtanShifted
    q11EdgeS003G001082P05AtanIndex_exact q11EdgeS003G001082P05AtanRatio_exact q11EdgeS003G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G001082P05AtanSeries.lo = N3.frac (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ddaa6f9f2bcebb48
  have hBridge9 : q11EdgeS003G001082P05AtanSeries.hi = N3.frac (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93980994e2339c21
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-465229226057629726911048690700539070986679898850608066650435643725191241998736229552582721101860836345349697224372172353323590560060442815706656593847814093125 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G001082P05AtanSeries.lo) = N3.frac (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-465229226053472216516025507612491579958642846682043255789000600338889941021555614570767830500089744448268028313586475033088926161968735845191234248820239730363 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G001082P05AtanSeries.hi) = N3.frac (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G001082P05AtanShifted.lo = N3.frac (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8daa4da56fc1d8cb
  have hBridge21 : q11EdgeS003G001082P05AtanShifted.hi = N3.frac (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4727b55cbeef26e1
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G001082P05AtanSeries.lo) = q11EdgeS003G001082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G001082P05AtanSeries.hi) = q11EdgeS003G001082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G001082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eccf4ecace65f7c9 : q11EdgeS003G001082P05AtanPositive.lo = N3.frac (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f65d6e11f85a14c2 : q11EdgeS003G001082P05AtanPositive.hi = N3.frac (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G001082P05AtanPositive_exact : atanP q11EdgeS003G001082P05AtanMagnitude = q11EdgeS003G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G001082P05AtanMagnitude q11EdgeS003G001082P05AtanReduced q11EdgeS003G001082P05AtanShifted q11EdgeS003G001082P05AtanPositive
    q11EdgeS003G001082P05AtanReduced_exact q11EdgeS003G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05AtanMagnitude = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt7 : (1 : Int) * 535058688925000000000 < (3806112764579690528893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3271054075654690528892 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G001082P05AtanShifted.lo = N3.frac (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8daa4da56fc1d8cb
  have hBridge24 : q11EdgeS003G001082P05AtanShifted.hi = N3.frac (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4727b55cbeef26e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (294191053137408776446314095157335675423989214759126342498236738802942464066690150738585067537483635750582666083831070643971352257868323367101400298203561416592082143627080969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P05AtanShifted.hi) = N3.frac (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (294191053135426321000138435178166027381682906729483014817619975393525438005121275686234696806700232718201892936096910538985903062553657174660795924470417761125629175787522807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P05AtanShifted.lo) = N3.frac (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G001082P05AtanPositive.lo = N3.frac (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eccf4ecace65f7c9
  have hBridge46 : q11EdgeS003G001082P05AtanPositive.hi = N3.frac (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f65d6e11f85a14c2
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G001082P05AtanShifted.hi) = q11EdgeS003G001082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G001082P05AtanShifted.lo) = q11EdgeS003G001082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G001082P05AtanValue_exact : atanI q11EdgeS003G001082P05AtanArgument = q11EdgeS003G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G001082P05AtanArgument q11EdgeS003G001082P05AtanMagnitude q11EdgeS003G001082P05AtanPositive q11EdgeS003G001082P05AtanValue
    q11EdgeS003G001082P05AtanMagnitude_exact q11EdgeS003G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05AtanArgument = N3.frac (3806112764579690528893) (535058688925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (535058688925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535058688924999999999 rfl
  have hInt7 : (0 : Int) * 535058688925000000000 ≤ (3806112764579690528893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3806112764579690528893 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G001082P05AtanPositive.lo = N3.frac (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eccf4ecace65f7c9
  have hBridge10 : q11EdgeS003G001082P05AtanPositive.hi = N3.frac (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f65d6e11f85a14c2
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1573547128670 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1095752338141533841358360208962246216657255858260741873275511987141090417575092122279494919288022814473981110857774089595770101138912812329617470155485244810422456737842855936 rfl
  have hInt13 : (3014576515214090784978395708823435532708786901516863165771446450721717129388267228205501496419643128747514023344433657128918535664950547405341995698741430603905763532393777911 : Int) * 1099511627776 < ((1573547128670 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1010674518039633451995127360946313837794153298367970318756986008228771680411315953787889385123696510652614470378310816098661203448364438100199437348278211189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G001082P05AtanPositive.lo) = N3.frac (1573547128670) 1099511627776 := root129_rdn_cert (1573547128670 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1573547128672 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1169058308158566912886978100257232735855558485174926243672937257537181368638467315741246532895152535689378299078335905406999558375218619887196728514796330116188161206206332927 rfl
  have hInt17 : (3014576515216073240435103503083511017217860647396049293724320259914277716409998593234701177640358572160231718014226413859536962766445638126254756595410960511521301037752153353 : Int) * 1099511627776 ≤ (1573547128672 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 937368548022600380466509469651327318595850671453785948359560737832680729347940760326137771516566789437217282157749000287431746212058630542620178988967125883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G001082P05AtanPositive.hi) = N3.frac (1573547128672) 1099511627776 := root129_rup_cert (1573547128672 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G001082P05AtanValue.lo = N3.frac (786773564335) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G001082P05AtanValue.hi = N3.frac (49173347771) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1573547128670 : Int) * 549755813888 = (786773564335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G001082P05AtanPositive.lo) = q11EdgeS003G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1573547128672 : Int) * 34359738368 = (49173347771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G001082P05AtanPositive.hi) = q11EdgeS003G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G001082P05 : EV := ⟨⟨((-313144623255 : Rat) / 549755813888), ((-156572311627 : Rat) / 274877906944)⟩, ⟨((926680803745 : Rat) / 2199023255552), ((463340401873 : Rat) / 1099511627776)⟩, ⟨((786773564335 : Rat) / 549755813888), ((49173347771 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G001082P05AtU_exact : edge q11EdgeS003G001082P05U q11EdgeS003G001082Y = q11EdgeS003G001082P05 := by
  refine q11Edge082_exact q11EdgeS003G001082P05U q11EdgeS003G001082Y q11EdgeS003G001082P05LogArgument q11EdgeS003G001082P05AtanArgument q11EdgeS003G001082P05LogValue q11EdgeS003G001082P05AtanValue q11EdgeS003G001082P05
    q11EdgeS003G001082P05LogArgument_exact q11EdgeS003G001082P05AtanArgument_exact q11EdgeS003G001082P05LogValue_exact q11EdgeS003G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G001082P05U = N3.frac (3806112764579690528893) (2521836944420902722500) := rfl
  have hBridge5 : q11EdgeS003G001082Y = N3.frac (214023475570000000) (1008734777768361089) := rfl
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
  have hInt17 : 0 < (2521836944420902722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521836944420902722499 rfl
  have hInt18 : (0 : Int) * 2521836944420902722500 ≤ (3806112764579690528893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3806112764579690528893 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008734777768361089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008734777768361088 rfl
  have hInt22 : (0 : Int) * 1008734777768361089 ≤ (214023475570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214023475570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G001082P05LogValue.lo = N3.frac (926680803745) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G001082P05LogValue.hi = N3.frac (463340401873) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (926680803745 : Int) * (2199023255552 : Int) = (926680803745 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) = N3.frac (926680803745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (463340401873 : Int) * (1099511627776 : Int) = (463340401873 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) = N3.frac (463340401873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G001082P05AtanValue.lo = N3.frac (786773564335) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G001082P05AtanValue.hi = N3.frac (49173347771) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((926680803745 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1272342451807 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1272342451807) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3806112764579690528893 : Int) * (-1272342451807 : Int) * (5545578087491761588190650040320000 : Int) = (-4842678846739242433369016193559651 : Int) * 2521836944420902722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4842678846739242433369016193559651) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214023475570000000 : Int) * (786773564335 : Int) * (4332482880852938740773945344 : Int) = (1315531349418544498405859375 : Int) * 1008734777768361089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.lo) = N3.frac (1315531349418544498405859375) (4332482880852938740773945344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4332482880852938740773945344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5545578087491761588190650040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4842678846739242433369016193559651 : Int) * 4332482880852938740773945344 + (1315531349418544498405859375 : Int) * 5545578087491761588190650040320000) * (5545578087491761588190650040320000 : Int) = (-3158798719483505475409516193559651 : Int) * 5545578087491761588190650040320000 * 4332482880852938740773945344 := rfl
  have hBridge57 : ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.lo)) = N3.frac (-3158798719483505475409516193559651) (5545578087491761588190650040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((463340401873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636171225903 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-636171225903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2521836944420902722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3806112764579690528893 : Int) * (-636171225903 : Int) * (2772789043745880794095325020160000 : Int) = (-2421339423367718160302218251515379 : Int) * 2521836944420902722500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2421339423367718160302218251515379) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008734777768361089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270780180053308671298371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214023475570000000 : Int) * (49173347771 : Int) * (270780180053308671298371584 : Int) = (82220709338763534800546875 : Int) * 1008734777768361089 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.hi) = N3.frac (82220709338763534800546875) (270780180053308671298371584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270780180053308671298371584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2772789043745880794095325020160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2421339423367718160302218251515379 : Int) * 270780180053308671298371584 + (82220709338763534800546875 : Int) * 2772789043745880794095325020160000) * (2772789043745880794095325020160000 : Int) = (-1579399359738779563944618251515379 : Int) * 2772789043745880794095325020160000 * 270780180053308671298371584 := rfl
  have hBridge77 : ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.hi)) = N3.frac (-1579399359738779563944618251515379) (2772789043745880794095325020160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5545578087491761588190650040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-626289246510 : Int) * 5545578087491761588190650040320000 ≤ (-3158798719483505475409516193559651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528709650357237797710560518733824 rfl
  have hInt80 : (-3158798719483505475409516193559651 : Int) * 1099511627776 < ((-626289246510 : Int)+1) * 5545578087491761588190650040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4016868437134523790480089521586175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.lo))) = N3.frac (-626289246510) 1099511627776 := root129_rdn_cert (-626289246510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2772789043745880794095325020160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-626289246508 : Int)-1) * 2772789043745880794095325020160000 < (-1579399359738779563944618251515379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260604902104989956868291633872895 rfl
  have hInt84 : (-1579399359738779563944618251515379 : Int) * 1099511627776 ≤ (-626289246508 : Int) * 2772789043745880794095325020160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1512184141640890837227033386287104 rfl
  have hBridge85 : (rup ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.hi))) = N3.frac (-626289246508) 1099511627776 := root129_rup_cert (-626289246508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G001082P05.g.lo = N3.frac (-313144623255) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-626289246510 : Int) * 549755813888 = (-313144623255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.lo))) = q11EdgeS003G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G001082P05.g.hi = N3.frac (-156572311627) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-626289246508 : Int) * 274877906944 = (-156572311627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G001082Y * q11EdgeS003G001082P05AtanValue.hi))) = q11EdgeS003G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G001082P05.l.lo = N3.frac (926680803745) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (926680803745 : Int) * 2199023255552 = (926680803745 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.lo) = q11EdgeS003G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G001082P05.l.hi = N3.frac (463340401873) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (463340401873 : Int) * 1099511627776 = (463340401873 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G001082P05LogValue.hi) = q11EdgeS003G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G001082P05.a.lo = N3.frac (786773564335) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786773564335 : Int) * 549755813888 = (786773564335 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G001082P05AtanValue.lo = q11EdgeS003G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G001082P05.a.hi = N3.frac (49173347771) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (49173347771 : Int) * 34359738368 = (49173347771 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G001082P05AtanValue.hi = q11EdgeS003G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G001082P05_exact : edge (q11EdgeS003G001082X - pinnedEdge 5) q11EdgeS003G001082Y = q11EdgeS003G001082P05 := by
  rw [q11EdgeS003G001082P05U_exact]
  exact q11EdgeS003G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
