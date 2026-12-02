/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082F00U : Rat := ((14568084124972396268229 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082F00LogArgument : Rat := ((214933888676728770238695535495257685314796441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082F00AtanArgument : Rat := ((2081154874996056609747 : Rat) / 234947393350000000000)
theorem q11EdgeS003G022082F00U_exact : q11EdgeS003G022082X + frequencyEdge 0 = q11EdgeS003G022082F00U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 2 + (1 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (14568084124972396268229 : Int) * 5103156446461967605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G022082X + frequencyEdge 0) = N3.frac (14568084124972396268229) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082F00U = N3.frac (14568084124972396268229) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14568084124972396268229 : Int) * 5103156446461967605000 = (14568084124972396268229 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X + frequencyEdge 0) = q11EdgeS003G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082F00LogArgument_exact : q11EdgeS003G022082F00U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082F00LogArgument := by
  have hBridge1 : q11EdgeS003G022082F00U = N3.frac (14568084124972396268229) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14568084124972396268229 : Int) * (14568084124972396268229 : Int) * (26042205717066336838811277728069436025000000 : Int) = (212229075072272748651793035495257685314796441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082F00U * q11EdgeS003G022082F00U) = N3.frac (212229075072272748651793035495257685314796441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00U ^ 2) = (q11EdgeS003G022082F00U * q11EdgeS003G022082F00U) := pow_two q11EdgeS003G022082F00U
  have hBridge8 : (q11EdgeS003G022082F00U ^ 2) = N3.frac (212229075072272748651793035495257685314796441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((212229075072272748651793035495257685314796441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082F00U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082F00LogArgument = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 = (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082F00U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082F00AtanArgument_exact : q11EdgeS003G022082F00U / q11EdgeS003G022082Y = q11EdgeS003G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G022082F00U = N3.frac (14568084124972396268229) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14568084124972396268229 : Int) * 1020631289292393521 * (234947393350000000000 : Int) = (2081154874996056609747 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082F00U / q11EdgeS003G022082Y) = N3.frac (2081154874996056609747) (234947393350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082F00AtanArgument = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hInt10 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2081154874996056609747 : Int) * 234947393350000000000 = (2081154874996056609747 : Int) * 234947393350000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082F00U / q11EdgeS003G022082Y) = q11EdgeS003G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082F00LogK : Int := 3
def q11EdgeS003G022082F00LogDown : Rat := ((1134323607083 : Rat) / 1099511627776)
def q11EdgeS003G022082F00LogUp : Rat := ((283580901771 : Rat) / 274877906944)
def q11EdgeS003G022082F00LogY : Rat := ((34811979307 : Rat) / 2233835234859)
theorem q11EdgeS003G022082F00LogK_exact : logRed q11EdgeS003G022082F00LogArgument = q11EdgeS003G022082F00LogK := by
  have hBridge1 : q11EdgeS003G022082F00LogArgument = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1533234742874628325626856515395027394546839 : Int) * 214933888676728770238695535495257685314796441 + (12654231716031136475991503711943073808711949 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082F00LogArgument.num = (214933888676728770238695535495257685314796441 : Int) ∧ q11EdgeS003G022082F00LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (-1533234742874628325626856515395027394546839) (12654231716031136475991503711943073808711949) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214933888676728770238695535495257685314796441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214933888676728770238695535495257685314796441 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214933888676728770238695535495257685314796441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (208337645736530694710490221824555488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214933888676728770238695535495257685314796441 : Int) * 1 * (208337645736530694710490221824555488200000000 : Int) = (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082F00LogArgument / pow2z (3 : Int)) = N3.frac (214933888676728770238695535495257685314796441) (208337645736530694710490221824555488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (208337645736530694710490221824555488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208337645736530694710490221824555488199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214933888676728770238695535495257685314796441 : Int) * 3 ≤ (4 : Int) * 208337645736530694710490221824555488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188548916915936468125874280812448896855610677 rfl
  have hBridge42 : (q11EdgeS003G022082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (208337645736530694710490221824555488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208337645736530694710490221824555488199999999 rfl
  have hInt45 : (2 : Int) * 208337645736530694710490221824555488200000000 ≤ (214933888676728770238695535495257685314796441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228126374557124921295106162836662079544389323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214933888676728770238695535495257685314796441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G022082F00LogDown_exact : rdn (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK) = q11EdgeS003G022082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogArgument = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208337645736530694710490221824555488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214933888676728770238695535495257685314796441 : Int) * 1 * (208337645736530694710490221824555488200000000 : Int) = (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK) = N3.frac (214933888676728770238695535495257685314796441) (208337645736530694710490221824555488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208337645736530694710490221824555488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134323607083 : Int) * 208337645736530694710490221824555488200000000 ≤ (214933888676728770238695535495257685314796441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133930929647695476024172950937762901401545216 rfl
  have hInt18 : (214933888676728770238695535495257685314796441 : Int) * 1099511627776 < ((1134323607083 : Int)+1) * 208337645736530694710490221824555488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74406716088835218686317270886792586798454783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK)) = N3.frac (1134323607083) 1099511627776 := root129_rdn_cert (1134323607083 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F00LogDown = N3.frac (1134323607083) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134323607083 : Int) * 1099511627776 = (1134323607083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK)) = q11EdgeS003G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F00LogUp_exact : rup (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK) = q11EdgeS003G022082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogArgument = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208337645736530694710490221824555488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214933888676728770238695535495257685314796441 : Int) * 1 * (208337645736530694710490221824555488200000000 : Int) = (214933888676728770238695535495257685314796441 : Int) * 26042205717066336838811277728069436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK) = N3.frac (214933888676728770238695535495257685314796441) (208337645736530694710490221824555488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208337645736530694710490221824555488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134323607084 : Int)-1) * 208337645736530694710490221824555488200000000 < (214933888676728770238695535495257685314796441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133930929647695476024172950937762901401545215 rfl
  have hInt18 : (214933888676728770238695535495257685314796441 : Int) * 1099511627776 ≤ (1134323607084 : Int) * 208337645736530694710490221824555488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74406716088835218686317270886792586798454784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK)) = N3.frac (1134323607084) 1099511627776 := root129_rup_cert (1134323607084 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082F00LogUp = N3.frac (283580901771) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134323607084 : Int) * 274877906944 = (283580901771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082F00LogArgument / pow2z q11EdgeS003G022082F00LogK)) = q11EdgeS003G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082F00LogY_exact : logCoordinate q11EdgeS003G022082F00LogDown = q11EdgeS003G022082F00LogY := by
  have hBridge1 : q11EdgeS003G022082F00LogDown = N3.frac (1134323607083) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134323607083 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34811979307 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082F00LogDown - (1 : Rat)) = N3.frac (34811979307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134323607083 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233835234859 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082F00LogDown + (1 : Rat)) = N3.frac (2233835234859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34811979307 : Int) * 1099511627776 * (2233835234859 : Int) = (34811979307 : Int) * 1099511627776 * (2233835234859 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082F00LogDown - (1 : Rat)) / (q11EdgeS003G022082F00LogDown + (1 : Rat))) = N3.frac (34811979307) (2233835234859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082F00LogDown = ((q11EdgeS003G022082F00LogDown - (1 : Rat)) / (q11EdgeS003G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082F00LogDown = N3.frac (34811979307) (2233835234859) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt23 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34811979307 : Int) * 2233835234859 = (34811979307 : Int) * 2233835234859 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082F00LogDown = q11EdgeS003G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082F00LogH0 : Rat := ((56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132 : Rat) / 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685)
def q11EdgeS003G022082F00LogH1 : Rat := ((3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303 : Rat) / 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885)
def q11EdgeS003G022082F00LogH2 : Rat := ((455673315773646586492425099033280323777865634137737305954348757012712256992 : Rat) / 2277971342024167967197885140518212331452107809855467433756803906905517022085)
def q11EdgeS003G022082F00LogH3 : Rat := ((91318342642323035582517641160670310576156451017645 : Rat) / 639107652984825796803328467417340951714384156196799)
def q11EdgeS003G022082F00LogH4 : Rat := ((2033375010614912575631516 : Rat) / 18296739473824400192082897)
def q11EdgeS003G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F00LogP1 : Rat := ((1211873903270996200249 : Rat) / 4990019856497563688749881)
def q11EdgeS003G022082F00LogP2 : Rat := ((1468638357429279854861289344243396107662001 : Rat) / 24900298168239966109220589639636660456404577514161)
def q11EdgeS003G022082F00LogP3 : Rat := ((1779804498711325838593291801624406646218270623647701786204038249 : Rat) / 124252982292227343665339189482811581715569516901207314568552940376664564841)
def q11EdgeS003G022082F00LogP4 : Rat := ((2156898624912573170657646084652186979952773497574557425115666095259700381898459324001 : Rat) / 620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921)
def q11EdgeS003G022082F00LogP5 : Rat := ((2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249 : Rat) / 3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401)
def q11EdgeS003G022082F00LogP6 : Rat := ((3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001 : Rat) / 15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281)
theorem q11EdgeS003G022082F00LogH6_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 6 0 = q11EdgeS003G022082F00LogH6 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082F00LogH5_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 5 1 = q11EdgeS003G022082F00LogH5 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4990019856497563688749881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH6)) = q11EdgeS003G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 5 0 q11EdgeS003G022082F00LogH6 q11EdgeS003G022082F00LogH5 q11EdgeS003G022082F00LogH6_exact hBridge32
theorem q11EdgeS003G022082F00LogH4_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 4 2 = q11EdgeS003G022082F00LogH4 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH4 = N3.frac (2033375010614912575631516) (18296739473824400192082897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54890218421473200576248691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (1 : Int) * (54890218421473200576248691 : Int) = (1211873903270996200249 : Int) * 4990019856497563688749881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH5) = N3.frac (1211873903270996200249) (54890218421473200576248691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54890218421473200576248691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18296739473824400192082897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54890218421473200576248691 + (1211873903270996200249 : Int) * 9) * (18296739473824400192082897 : Int) = (2033375010614912575631516 : Int) * 9 * 54890218421473200576248691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH5)) = N3.frac (2033375010614912575631516) (18296739473824400192082897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18296739473824400192082897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18296739473824400192082897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2033375010614912575631516 : Int) * 18296739473824400192082897 = (2033375010614912575631516 : Int) * 18296739473824400192082897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH5)) = q11EdgeS003G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 4 1 q11EdgeS003G022082F00LogH5 q11EdgeS003G022082F00LogH4 q11EdgeS003G022082F00LogH5_exact hBridge32
theorem q11EdgeS003G022082F00LogH3_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 3 3 = q11EdgeS003G022082F00LogH3 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH3 = N3.frac (91318342642323035582517641160670310576156451017645) (639107652984825796803328467417340951714384156196799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH4 = N3.frac (2033375010614912575631516) (18296739473824400192082897) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18296739473824400192082897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91301093283546542400475495345334421673483450885257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (2033375010614912575631516 : Int) * (91301093283546542400475495345334421673483450885257 : Int) = (2464194110927597434592259333698414667571447484 : Int) * 4990019856497563688749881 * 18296739473824400192082897 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH4) = N3.frac (2464194110927597434592259333698414667571447484) (91301093283546542400475495345334421673483450885257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91301093283546542400475495345334421673483450885257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (639107652984825796803328467417340951714384156196799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91301093283546542400475495345334421673483450885257 + (2464194110927597434592259333698414667571447484 : Int) * 7) * (639107652984825796803328467417340951714384156196799 : Int) = (91318342642323035582517641160670310576156451017645 : Int) * 7 * 91301093283546542400475495345334421673483450885257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH4)) = N3.frac (91318342642323035582517641160670310576156451017645) (639107652984825796803328467417340951714384156196799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639107652984825796803328467417340951714384156196799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (639107652984825796803328467417340951714384156196799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91318342642323035582517641160670310576156451017645 : Int) * 639107652984825796803328467417340951714384156196799 = (91318342642323035582517641160670310576156451017645 : Int) * 639107652984825796803328467417340951714384156196799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH4)) = q11EdgeS003G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 3 2 q11EdgeS003G022082F00LogH4 q11EdgeS003G022082F00LogH3 q11EdgeS003G022082F00LogH4_exact hBridge32
theorem q11EdgeS003G022082F00LogH2_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 2 4 = q11EdgeS003G022082F00LogH2 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH2 = N3.frac (455673315773646586492425099033280323777865634137737305954348757012712256992) (2277971342024167967197885140518212331452107809855467433756803906905517022085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH3 = N3.frac (91318342642323035582517641160670310576156451017645) (639107652984825796803328467417340951714384156196799) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (639107652984825796803328467417340951714384156196799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455594268404833593439577028103642466290421561971093486751360781381103404417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (91318342642323035582517641160670310576156451017645 : Int) * (455594268404833593439577028103642466290421561971093486751360781381103404417 : Int) = (15809473762598610569614185927571497488814433328763840597595126321770515 : Int) * 4990019856497563688749881 * 639107652984825796803328467417340951714384156196799 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH3) = N3.frac (15809473762598610569614185927571497488814433328763840597595126321770515) (455594268404833593439577028103642466290421561971093486751360781381103404417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455594268404833593439577028103642466290421561971093486751360781381103404417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2277971342024167967197885140518212331452107809855467433756803906905517022085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455594268404833593439577028103642466290421561971093486751360781381103404417 + (15809473762598610569614185927571497488814433328763840597595126321770515 : Int) * 5) * (2277971342024167967197885140518212331452107809855467433756803906905517022085 : Int) = (455673315773646586492425099033280323777865634137737305954348757012712256992 : Int) * 5 * 455594268404833593439577028103642466290421561971093486751360781381103404417 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH3)) = N3.frac (455673315773646586492425099033280323777865634137737305954348757012712256992) (2277971342024167967197885140518212331452107809855467433756803906905517022085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2277971342024167967197885140518212331452107809855467433756803906905517022085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2277971342024167967197885140518212331452107809855467433756803906905517022085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455673315773646586492425099033280323777865634137737305954348757012712256992 : Int) * 2277971342024167967197885140518212331452107809855467433756803906905517022085 = (455673315773646586492425099033280323777865634137737305954348757012712256992 : Int) * 2277971342024167967197885140518212331452107809855467433756803906905517022085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH3)) = q11EdgeS003G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 2 3 q11EdgeS003G022082F00LogH3 q11EdgeS003G022082F00LogH2 q11EdgeS003G022082F00LogH3_exact hBridge32
theorem q11EdgeS003G022082F00LogH1_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 1 5 = q11EdgeS003G022082F00LogH1 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH1 = N3.frac (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303) (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH2 = N3.frac (455673315773646586492425099033280323777865634137737305954348757012712256992) (2277971342024167967197885140518212331452107809855467433756803906905517022085) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2277971342024167967197885140518212331452107809855467433756803906905517022085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (455673315773646586492425099033280323777865634137737305954348757012712256992 : Int) * (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) = (552218599803046290444723225410679483529042221989927780138207397396356699304635293610420782391008 : Int) * 4990019856497563688749881 * 2277971342024167967197885140518212331452107809855467433756803906905517022085 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH2) = N3.frac (552218599803046290444723225410679483529042221989927780138207397396356699304635293610420782391008) (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 + (552218599803046290444723225410679483529042221989927780138207397396356699304635293610420782391008 : Int) * 3) * (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) = (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303 : Int) * 3 * 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH2)) = N3.frac (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303) (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303 : Int) * 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 = (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303 : Int) * 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH2)) = q11EdgeS003G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 1 4 q11EdgeS003G022082F00LogH2 q11EdgeS003G022082F00LogH1 q11EdgeS003G022082F00LogH2_exact hBridge32
theorem q11EdgeS003G022082F00LogH0_exact : hsum (q11EdgeS003G022082F00LogY ^ 2) 0 6 = q11EdgeS003G022082F00LogH0 := by
  have hBridge1 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt2 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge6 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge8 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082F00LogH0 = N3.frac (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132) (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082F00LogH1 = N3.frac (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303) (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885) := rfl
  have hInt19 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1211873903270996200249 : Int) * (3789592961677470116957333176296109852582538558919583835505052657538417782651252671070145773955098303 : Int) * (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) = (4592508814276370430907898515596036642798507438776031014982953566485875456739749947166934172841942080489643517454268077447 : Int) * 4990019856497563688749881 * 11367122229233001212000665359212097519297028550092781723174743350423064277855844107329606059518121885 := rfl
  have hBridge23 : ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH1) = N3.frac (4592508814276370430907898515596036642798507438776031014982953566485875456739749947166934172841942080489643517454268077447) (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 + (4592508814276370430907898515596036642798507438776031014982953566485875456739749947166934172841942080489643517454268077447 : Int) * 1) * (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) = (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132 : Int) * 1 * 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH1)) = N3.frac (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132) (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132 : Int) * 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 = (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132 : Int) * 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082F00LogY ^ 2) * q11EdgeS003G022082F00LogH1)) = q11EdgeS003G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 0 5 q11EdgeS003G022082F00LogH1 q11EdgeS003G022082F00LogH0 q11EdgeS003G022082F00LogH1_exact hBridge32
theorem q11EdgeS003G022082F00LogP0_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F00LogP0 := by
  have hBridge1 : q11EdgeS003G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082F00LogP1_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F00LogP1 := by
  have hBridge1 : q11EdgeS003G022082F00LogP1 = N3.frac (1211873903270996200249) (4990019856497563688749881) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1211873903270996200249 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 1 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP0 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1211873903270996200249 : Int) * 4990019856497563688749881 = (1211873903270996200249 : Int) * 4990019856497563688749881 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP0 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 0 q11EdgeS003G022082F00LogP0 q11EdgeS003G022082F00LogP1 q11EdgeS003G022082F00LogP0_exact hBridge19
theorem q11EdgeS003G022082F00LogP2_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F00LogP2 := by
  have hBridge1 : q11EdgeS003G022082F00LogP2 = N3.frac (1468638357429279854861289344243396107662001) (24900298168239966109220589639636660456404577514161) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP1 = N3.frac (1211873903270996200249) (4990019856497563688749881) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24900298168239966109220589639636660456404577514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211873903270996200249 : Int) * (1211873903270996200249 : Int) * (24900298168239966109220589639636660456404577514161 : Int) = (1468638357429279854861289344243396107662001 : Int) * 4990019856497563688749881 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP1 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (1468638357429279854861289344243396107662001) (24900298168239966109220589639636660456404577514161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24900298168239966109220589639636660456404577514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24900298168239966109220589639636660456404577514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1468638357429279854861289344243396107662001 : Int) * 24900298168239966109220589639636660456404577514161 = (1468638357429279854861289344243396107662001 : Int) * 24900298168239966109220589639636660456404577514161 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP1 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 1 q11EdgeS003G022082F00LogP1 q11EdgeS003G022082F00LogP2 q11EdgeS003G022082F00LogP1_exact hBridge19
theorem q11EdgeS003G022082F00LogP3_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F00LogP3 := by
  have hBridge1 : q11EdgeS003G022082F00LogP3 = N3.frac (1779804498711325838593291801624406646218270623647701786204038249) (124252982292227343665339189482811581715569516901207314568552940376664564841) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP2 = N3.frac (1468638357429279854861289344243396107662001) (24900298168239966109220589639636660456404577514161) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (24900298168239966109220589639636660456404577514161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124252982292227343665339189482811581715569516901207314568552940376664564841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1468638357429279854861289344243396107662001 : Int) * (1211873903270996200249 : Int) * (124252982292227343665339189482811581715569516901207314568552940376664564841 : Int) = (1779804498711325838593291801624406646218270623647701786204038249 : Int) * 24900298168239966109220589639636660456404577514161 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP2 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (1779804498711325838593291801624406646218270623647701786204038249) (124252982292227343665339189482811581715569516901207314568552940376664564841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124252982292227343665339189482811581715569516901207314568552940376664564841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124252982292227343665339189482811581715569516901207314568552940376664564841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1779804498711325838593291801624406646218270623647701786204038249 : Int) * 124252982292227343665339189482811581715569516901207314568552940376664564841 = (1779804498711325838593291801624406646218270623647701786204038249 : Int) * 124252982292227343665339189482811581715569516901207314568552940376664564841 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP2 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 2 q11EdgeS003G022082F00LogP2 q11EdgeS003G022082F00LogP3 q11EdgeS003G022082F00LogP2_exact hBridge19
theorem q11EdgeS003G022082F00LogP4_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F00LogP4 := by
  have hBridge1 : q11EdgeS003G022082F00LogP4 = N3.frac (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001) (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP3 = N3.frac (1779804498711325838593291801624406646218270623647701786204038249) (124252982292227343665339189482811581715569516901207314568552940376664564841) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (124252982292227343665339189482811581715569516901207314568552940376664564841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1779804498711325838593291801624406646218270623647701786204038249 : Int) * (1211873903270996200249 : Int) * (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 : Int) = (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001 : Int) * 124252982292227343665339189482811581715569516901207314568552940376664564841 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP3 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001) (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001 : Int) * 620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 = (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001 : Int) * 620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP3 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 3 q11EdgeS003G022082F00LogP3 q11EdgeS003G022082F00LogP4 q11EdgeS003G022082F00LogP3_exact hBridge19
theorem q11EdgeS003G022082F00LogP5_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F00LogP5 := by
  have hBridge1 : q11EdgeS003G022082F00LogP5 = N3.frac (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249) (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP4 = N3.frac (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001) (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2156898624912573170657646084652186979952773497574557425115666095259700381898459324001 : Int) * (1211873903270996200249 : Int) * (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 : Int) = (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249 : Int) * 620024848867254611563672655957023501052565193641424457627713273659439869701227860399796694155533921 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP4 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249) (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249 : Int) * 3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 = (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249 : Int) * 3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP4 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 4 q11EdgeS003G022082F00LogP4 q11EdgeS003G022082F00LogP5 q11EdgeS003G022082F00LogP4_exact hBridge19
theorem q11EdgeS003G022082F00LogP6_exact : (q11EdgeS003G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F00LogP6 := by
  have hBridge1 : q11EdgeS003G022082F00LogP6 = N3.frac (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001) (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281) := rfl
  have hBridge2 : q11EdgeS003G022082F00LogP5 = N3.frac (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249) (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401) := rfl
  have hBridge3 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hInt4 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge8 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge10 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge9.trans hBridge8
  have hInt11 : (3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2613889155532644413771567056473518542260525242515712295584207377091337771559894125016530103654556167876249 : Int) * (1211873903270996200249 : Int) * (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 : Int) = (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001 : Int) * 3093936307369501470829272442167858121807647413613287947287779834119036492806051225923178423479571864850230824151906580213401 * 4990019856497563688749881 := rfl
  have hBridge15 : (q11EdgeS003G022082F00LogP5 * (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001) (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001 : Int) * 15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 = (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001 : Int) * 15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 := rfl
  have hBridge19 : (q11EdgeS003G022082F00LogP5 * (q11EdgeS003G022082F00LogY ^ 2)) = q11EdgeS003G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00LogY ^ 2) 5 q11EdgeS003G022082F00LogP5 q11EdgeS003G022082F00LogP6 q11EdgeS003G022082F00LogP5_exact hBridge19
def q11EdgeS003G022082F00LogPositive : QI := ⟨((290080300013 : Rat) / 137438953472), ((1160321200053 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082F00LogPositive_exact : logPos q11EdgeS003G022082F00LogArgument q11EdgeS003G022082F00LogK = q11EdgeS003G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082F00LogArgument q11EdgeS003G022082F00LogK q11EdgeS003G022082F00LogDown q11EdgeS003G022082F00LogUp q11EdgeS003G022082F00LogY q11EdgeS003G022082F00LogH0 q11EdgeS003G022082F00LogP6 q11EdgeS003G022082F00LogPositive
    q11EdgeS003G022082F00LogDown_exact q11EdgeS003G022082F00LogUp_exact q11EdgeS003G022082F00LogY_exact q11EdgeS003G022082F00LogH0_exact q11EdgeS003G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00LogDown = N3.frac (1134323607083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082F00LogUp = N3.frac (283580901771) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G022082F00LogY = N3.frac (34811979307) (2233835234859) := rfl
  have hBridge7 : q11EdgeS003G022082F00LogH0 = N3.frac (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132) (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685) := rfl
  have hBridge8 : q11EdgeS003G022082F00LogP6 = N3.frac (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001) (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134323607083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134323607082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233835234859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233835234858 rfl
  have hInt15 : (0 : Int) * 2233835234859 ≤ (34811979307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34811979307 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G022082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34811979307 : Int) * (56726758143921803335634236004926328269783001090349055064624279912415488243567678891872104697964992797668054752969074905323132 : Int) * (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) = (1974770730659399545546222599524249689787174947337589742316703980040783749121379813437872399236094814282824359915302432415041855332429524 : Int) * 2233835234859 * 56722165635107526965203328106410732233140202582910279033609296958849002368110939141924937763792150855587565109451620637245685 := rfl
  have hBridge21 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0) = N3.frac (1974770730659399545546222599524249689787174947337589742316703980040783749121379813437872399236094814282824359915302432415041855332429524) (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1974770730659399545546222599524249689787174947337589742316703980040783749121379813437872399236094814282824359915302432415041855332429524 : Int) * (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) = (3949541461318799091092445199048499379574349894675179484633407960081567498242759626875744798472189628565648719830604864830083710664859048 : Int) * 1 * 126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) = N3.frac (3949541461318799091092445199048499379574349894675179484633407960081567498242759626875744798472189628565648719830604864830083710664859048) (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34487743484763635247418276214403644800153089340329084275200363846520747579439756571024057256319848522849438942158183776946715944577827020782332397721826162940379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34811979307 : Int) * (3167704053633073858649909930965735131330762291121585666223430317020081633515798517455494761633059779302019926620857035054986001 : Int) * (34487743484763635247418276214403644800153089340329084275200363846520747579439756571024057256319848522849438942158183776946715944577827020782332397721826162940379 : Int) = (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 2233835234859 * 15438803608512561830111229055105010059939759056929993452371832125436581677487200432465983784742992576396620807814461441623985758218559486859893355281 := rfl
  have hBridge31 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) = N3.frac (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307) (34487743484763635247418276214403644800153089340329084275200363846520747579439756571024057256319848522849438942158183776946715944577827020782332397721826162940379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233835234859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34811979307 : Int) * (34811979307 : Int) * (4990019856497563688749881 : Int) = (1211873903270996200249 : Int) * 2233835234859 * 2233835234859 := rfl
  have hBridge36 : (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) = N3.frac (1211873903270996200249) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G022082F00LogY ^ 2) = (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogY) := pow_two q11EdgeS003G022082F00LogY
  have hBridge38 : (q11EdgeS003G022082F00LogY ^ 2) = N3.frac (1211873903270996200249) (4990019856497563688749881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4990019856497563688749881 - (1211873903270996200249 : Int) * 1) * (4990019856497563688749881 : Int) = (4988807982594292692549632 : Int) * 1 * 4990019856497563688749881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2)) = N3.frac (4988807982594292692549632) (4990019856497563688749881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34487743484763635247418276214403644800153089340329084275200363846520747579439756571024057256319848522849438942158183776946715944577827020782332397721826162940379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4990019856497563688749881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34479367807408871242206895932446239581357197108838990177261550478080313109961416650312803843662594558193114767703951241766728929252375172028785895581041544921088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988807982594292692549632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 4990019856497563688749881 * (34479367807408871242206895932446239581357197108838990177261550478080313109961416650312803843662594558193114767703951241766728929252375172028785895581041544921088 : Int) = (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 34487743484763635247418276214403644800153089340329084275200363846520747579439756571024057256319848522849438942158183776946715944577827020782332397721826162940379 * (4988807982594292692549632 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))) = N3.frac (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307) (34479367807408871242206895932446239581357197108838990177261550478080313109961416650312803843662594558193114767703951241766728929252375172028785895581041544921088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34479367807408871242206895932446239581357197108838990177261550478080313109961416650312803843662594558193114767703951241766728929252375172028785895581041544921088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * (17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 : Int) = (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 1 * 34479367807408871242206895932446239581357197108838990177261550478080313109961416650312803843662594558193114767703951241766728929252375172028785895581041544921088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2)))) = N3.frac (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307) (17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G022082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G022082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G022082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283580901771 : Int) * 1099511627776 - (1134323607083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134323607083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134323607083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134323607083 : Int) = (1 : Int) * 1099511627776 * (1134323607083 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) / q11EdgeS003G022082F00LogDown) = N3.frac (1) (1134323607083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3949541461318799091092445199048499379574349894675179484633407960081567498242759626875744798472189628565648719830604864830083710664859048 : Int) * 17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 - (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415) * (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) = (29555255954721529172513774522508066153080747055350003988063158788566186979549726275859600278013043963090293648694995932270918338916307913100325174199868268933619 : Int) * 126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 * 17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) = N3.frac (29555255954721529172513774522508066153080747055350003988063158788566186979549726275859600278013043963090293648694995932270918338916307913100325174199868268933619) (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G022082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((29555255954721529172513774522508066153080747055350003988063158788566186979549726275859600278013043963090293648694995932270918338916307913100325174199868268933619 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) * (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Int) = (190853650481061242494358001530155844724030101811514669809569958226242558285144976498351405189211479710362366889796930638353407999743214449476865937031928254616276314225135022467 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogK : Rat) * L2.lo)) = N3.frac (190853650481061242494358001530155844724030101811514669809569958226242558285144976498351405189211479710362366889796930638353407999743214449476865937031928254616276314225135022467) (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3949541461318799091092445199048499379574349894675179484633407960081567498242759626875744798472189628565648719830604864830083710664859048 : Int) * 17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 + (110274047965774585338123307474192969917929424251060550033597865034659531729402735647241961935416974564155904588826933538939546273986681307 : Int) * 126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415) * (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) = (29555255954721529172525904667784301357467940619172165214754131025233803640053422041013412826503278264011490264507891799472975488421078875789608524290006803877389 : Int) * 126707972193211521394033651961272453781534905979870221584767847426516335663286946910268949282929597572952206298711815026899885994859333415 * 17239683903704435621103447966223119790678598554419495088630775239040156554980708325156401921831297279096557383851975620883364464626187586014392947790520772460544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) = N3.frac (29555255954721529172525904667784301357467940619172165214754131025233803640053422041013412826503278264011490264507891799472975488421078875789608524290006803877389) (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134323607083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29555255954721529172525904667784301357467940619172165214754131025233803640053422041013412826503278264011490264507891799472975488421078875789608524290006803877389 : Int) * 1134323607083 + (1 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) * (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) = (29555255955557430505076029535774489693642703802589556241748272366977191077799401573634585416342576901427628923292563595017058615413979541052788189397644557487629 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 * 1134323607083 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) / q11EdgeS003G022082F00LogDown)) = N3.frac (29555255955557430505076029535774489693642703802589556241748272366977191077799401573634585416342576901427628923292563595017058615413979541052788189397644557487629) (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G022082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29555255955557430505076029535774489693642703802589556241748272366977191077799401573634585416342576901427628923292563595017058615413979541052788189397644557487629 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920) * (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Int) = (190853650481140960257820716951582394198559752085950320350794159651784457087699464986760124344513656167957061179166488182470102664205613703836894981360722470795779262641409658493 : Int) * 948182614703743959160689638142271588487322920493072229874692638147208610523938957883602105700721350350310656111858659148585045554440317230791612128478642485329920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) / q11EdgeS003G022082F00LogDown)) + ((q11EdgeS003G022082F00LogK : Rat) * L2.hi)) = N3.frac (190853650481140960257820716951582394198559752085950320350794159651784457087699464986760124344513656167957061179166488182470102664205613703836894981360722470795779262641409658493) (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2320642400104 : Int) * 90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 ≤ (190853650481061242494358001530155844724030101811514669809569958226242558285144976498351405189211479710362366889796930638353407999743214449476865937031928254616276314225135022467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34471164285166731312740183844308283075760639284892739361753289731752284306367890403455225042419899139568511134260291532743800673522365897512058688685790949471872686077501243392 rfl
  have hInt114 : (190853650481061242494358001530155844724030101811514669809569958226242558285144976498351405189211479710362366889796930638353407999743214449476865937031928254616276314225135022467 : Int) * 1099511627776 < ((2320642400104 : Int)+1) * 90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55954576405421643698769676970956570257457260084640058439711996346434572013435248127619499698630949854716181259219881497020855923084872607926899682331535642528127313922498756607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogK : Rat) * L2.lo))) = N3.frac (2320642400104) 1099511627776 := root129_rdn_cert (2320642400104 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2320642400106 : Int)-1) * 90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 < (190853650481140960257820716951582394198559752085950320350794159651784457087699464986760124344513656167957061179166488182470102664205613703836894981360722470795779262641409658493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31696031462130727598993563792136654963289986262277042723560818940116292811889258309908278346896805911097606893428001122805888184719327072663290296527786977241358992886693101567 rfl
  have hInt118 : (190853650481140960257820716951582394198559752085950320350794159651784457087699464986760124344513656167957061179166488182470102664205613703836894981360722470795779262641409658493 : Int) * 1099511627776 ≤ (2320642400106 : Int) * 90425740690588375011509860815264853333217899369532797801465286078186856319803138531074724741050848994284692393480173029764656596607238505438958371017326592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58729709228457647412516297023128198369927913107255755077904467138070563507913880221166446394154043083187085500052171906958768411887911432775668074489539614758641007113306898432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) / q11EdgeS003G022082F00LogDown)) + ((q11EdgeS003G022082F00LogK : Rat) * L2.hi))) = N3.frac (2320642400106) 1099511627776 := root129_rup_cert (2320642400106 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G022082F00LogPositive.lo = N3.frac (290080300013) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G022082F00LogPositive.hi = N3.frac (1160321200053) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2320642400104 : Int) * 137438953472 = (290080300013 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogK : Rat) * L2.lo))) = q11EdgeS003G022082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2320642400106 : Int) * 549755813888 = (1160321200053 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G022082F00LogY * q11EdgeS003G022082F00LogP6) / ((1 : Rat) - (q11EdgeS003G022082F00LogY ^ 2))))) + ((q11EdgeS003G022082F00LogUp - q11EdgeS003G022082F00LogDown) / q11EdgeS003G022082F00LogDown)) + ((q11EdgeS003G022082F00LogK : Rat) * L2.hi))) = q11EdgeS003G022082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G022082F00LogValue : QI := ⟨((290080300013 : Rat) / 137438953472), ((1160321200053 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082F00LogValue_exact : logI q11EdgeS003G022082F00LogArgument = q11EdgeS003G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082F00LogArgument q11EdgeS003G022082F00LogK q11EdgeS003G022082F00LogPositive q11EdgeS003G022082F00LogValue q11EdgeS003G022082F00LogK_exact q11EdgeS003G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00LogArgument = N3.frac (214933888676728770238695535495257685314796441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (214933888676728770238695535495257685314796441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214933888676728770238695535495257685314796440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F00LogPositive.lo = N3.frac (290080300013) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G022082F00LogPositive.hi = N3.frac (1160321200053) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G022082F00LogValue.lo = N3.frac (290080300013) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G022082F00LogValue.hi = N3.frac (1160321200053) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (290080300013 : Int) * 137438953472 = (290080300013 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G022082F00LogPositive.lo = q11EdgeS003G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1160321200053 : Int) * 549755813888 = (1160321200053 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G022082F00LogPositive.hi = q11EdgeS003G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082F00AtanMagnitude : Rat := ((2081154874996056609747 : Rat) / 234947393350000000000)
def q11EdgeS003G022082F00AtanReduced : Rat := ((234947393350000000000 : Rat) / 2081154874996056609747)
def q11EdgeS003G022082F00AtanRatio : Rat := ((234947393350000000000 : Rat) / 2081154874996056609747)
def q11EdgeS003G022082F00AtanDown : Rat := ((31031735553 : Rat) / 274877906944)
def q11EdgeS003G022082F00AtanUp : Rat := ((124126942213 : Rat) / 1099511627776)
def q11EdgeS003G022082F00AtanIndex : Nat := 0
theorem q11EdgeS003G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082F00AtanArgument = q11EdgeS003G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082F00AtanArgument = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt5 : (0 : Int) * 234947393350000000000 ≤ (2081154874996056609747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2081154874996056609747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082F00AtanMagnitude = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hInt8 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2081154874996056609747 : Int) * 234947393350000000000 = (2081154874996056609747 : Int) * 234947393350000000000 := rfl
  have hBridge11 : q11EdgeS003G022082F00AtanArgument = q11EdgeS003G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082F00AtanMagnitude = q11EdgeS003G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G022082F00AtanMagnitude = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt5 : (1 : Int) * 234947393350000000000 < (2081154874996056609747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846207481646056609746 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (234947393350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 234947393350000000000 * (2081154874996056609747 : Int) = (234947393350000000000 : Int) * 1 * (2081154874996056609747 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082F00AtanMagnitude) = N3.frac (234947393350000000000) (2081154874996056609747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082F00AtanReduced = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hInt14 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234947393350000000000 : Int) * 2081154874996056609747 = (234947393350000000000 : Int) * 2081154874996056609747 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082F00AtanMagnitude) = q11EdgeS003G022082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082F00AtanIndex_exact : atIdx q11EdgeS003G022082F00AtanReduced = q11EdgeS003G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G022082F00AtanReduced = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2081154874996056609747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2081154874996056609746 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (234947393350000000000 : Int) * 8 < (1 : Int) * 2081154874996056609747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201575728196056609746 rfl
  have hBridge13 : q11EdgeS003G022082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G022082F00AtanIndex]
theorem q11EdgeS003G022082F00AtanRatio_exact : (q11EdgeS003G022082F00AtanReduced - (q11EdgeS003G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082F00AtanReduced * ((q11EdgeS003G022082F00AtanIndex : Rat) / 4)) = q11EdgeS003G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G022082F00AtanReduced = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G022082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G022082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G022082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((234947393350000000000 : Int) * 1 - (0 : Int) * 2081154874996056609747) * (2081154874996056609747 : Int) = (234947393350000000000 : Int) * 2081154874996056609747 * 1 := rfl
  have hBridge16 : (q11EdgeS003G022082F00AtanReduced - ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (234947393350000000000) (2081154874996056609747) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234947393350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2081154874996056609747 * 1 := rfl
  have hBridge22 : (q11EdgeS003G022082F00AtanReduced * ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082F00AtanReduced * ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (234947393350000000000 : Int) * 1 * (2081154874996056609747 : Int) = (234947393350000000000 : Int) * 2081154874996056609747 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F00AtanReduced - ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F00AtanReduced * ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (234947393350000000000) (2081154874996056609747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082F00AtanRatio = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hInt35 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2081154874996056609747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (234947393350000000000 : Int) * 2081154874996056609747 = (234947393350000000000 : Int) * 2081154874996056609747 := rfl
  have hBridge38 : ((q11EdgeS003G022082F00AtanReduced - ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082F00AtanReduced * ((q11EdgeS003G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082F00AtanDown_exact : rdn q11EdgeS003G022082F00AtanRatio = q11EdgeS003G022082F00AtanDown := by
  have hBridge1 : q11EdgeS003G022082F00AtanRatio = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hInt2 : 0 < (2081154874996056609747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124126942212 : Int) * 2081154874996056609747 ≤ (234947393350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1129055163653495059636 rfl
  have hInt4 : (234947393350000000000 : Int) * 1099511627776 < ((124126942212 : Int)+1) * 2081154874996056609747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952099711342561550110 rfl
  have hBridge5 : (rdn q11EdgeS003G022082F00AtanRatio) = N3.frac (124126942212) 1099511627776 := root129_rdn_cert (124126942212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124126942212 : Int) * 274877906944 = (31031735553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082F00AtanRatio) = q11EdgeS003G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082F00AtanUp_exact : rup q11EdgeS003G022082F00AtanRatio = q11EdgeS003G022082F00AtanUp := by
  have hBridge1 : q11EdgeS003G022082F00AtanRatio = N3.frac (234947393350000000000) (2081154874996056609747) := rfl
  have hInt2 : 0 < (2081154874996056609747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124126942213 : Int)-1) * 2081154874996056609747 < (234947393350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129055163653495059635 rfl
  have hInt4 : (234947393350000000000 : Int) * 1099511627776 ≤ (124126942213 : Int) * 2081154874996056609747 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952099711342561550111 rfl
  have hBridge5 : (rup q11EdgeS003G022082F00AtanRatio) = N3.frac (124126942213) 1099511627776 := root129_rup_cert (124126942213 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082F00AtanUp = N3.frac (124126942213) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124126942213 : Int) * 1099511627776 = (124126942213 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082F00AtanRatio) = q11EdgeS003G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082F00AtanH0 : Rat := ((134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251 : Rat) / (55 * 2 ^ 380))
def q11EdgeS003G022082F00AtanH1 : Rat := ((1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543 : Rat) / (165 * 2 ^ 304))
def q11EdgeS003G022082F00AtanH2 : Rat := ((4702179063434911091340700652204181903833640019102498218557130149710331 : Rat) / (55 * 2 ^ 228))
def q11EdgeS003G022082F00AtanH3 : Rat := ((62182888690461305002827394378048983165871442951 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G022082F00AtanH4 : Rat := ((822469783482175639668215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082F00AtanP1 : Rat := ((962968611431324215809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G022082F00AtanP2 : Rat := ((927308546601972683162554521741248805524481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G022082F00AtanP3 : Rat := ((892969023489701036241067614230468110824569777317095714276720129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G022082F00AtanP4 : Rat := ((859901140601062943472745341677130888349433210032012230102204117148671854265490319361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G022082F00AtanP5 : Rat := ((828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G022082F00AtanP6 : Rat := ((797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G022082F00AtanH6_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 6 0 = q11EdgeS003G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082F00AtanH5_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 5 1 = q11EdgeS003G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-962968611431324215809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH6)) = q11EdgeS003G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 5 0 q11EdgeS003G022082F00AtanH6 q11EdgeS003G022082F00AtanH5 q11EdgeS003G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd6049b4f37b3d1e : q11EdgeS003G022082F00AtanH4 = N3.frac (822469783482175639668215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanH4_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 4 2 = q11EdgeS003G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH4 = N3.frac (822469783482175639668215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dd6049b4f37b3d1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-962968611431324215809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-962968611431324215809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH5) = N3.frac (-962968611431324215809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-962968611431324215809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822469783482175639668215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH5)) = N3.frac (822469783482175639668215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822469783482175639668215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822469783482175639668215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH5)) = q11EdgeS003G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 4 1 q11EdgeS003G022082F00AtanH5 q11EdgeS003G022082F00AtanH4 q11EdgeS003G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9df503a97c0f7d13 : q11EdgeS003G022082F00AtanH3 = N3.frac (62182888690461305002827394378048983165871442951) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanH3_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 3 3 = q11EdgeS003G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH3 = N3.frac (62182888690461305002827394378048983165871442951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9df503a97c0f7d13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH4 = N3.frac (822469783482175639668215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dd6049b4f37b3d1e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-962968611431324215809 : Int) * (822469783482175639668215 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-88001398371561394819598325389828976424201215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH4) = N3.frac (-88001398371561394819598325389828976424201215) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-88001398371561394819598325389828976424201215 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62182888690461305002827394378048983165871442951 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH4)) = N3.frac (62182888690461305002827394378048983165871442951) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62182888690461305002827394378048983165871442951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62182888690461305002827394378048983165871442951 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH4)) = q11EdgeS003G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 3 2 q11EdgeS003G022082F00AtanH4 q11EdgeS003G022082F00AtanH3 q11EdgeS003G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e903886188d1578 : q11EdgeS003G022082F00AtanH2 = N3.frac (4702179063434911091340700652204181903833640019102498218557130149710331) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanH2_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 2 4 = q11EdgeS003G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH2 = N3.frac (4702179063434911091340700652204181903833640019102498218557130149710331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e903886188d1578
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH3 = N3.frac (62182888690461305002827394378048983165871442951) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9df503a97c0f7d13
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-962968611431324215809 : Int) * (62182888690461305002827394378048983165871442951 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-8554309996720302504138800622254618945299479852928507623421050830337 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH3) = N3.frac (-8554309996720302504138800622254618945299479852928507623421050830337) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-8554309996720302504138800622254618945299479852928507623421050830337 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4702179063434911091340700652204181903833640019102498218557130149710331 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH3)) = N3.frac (4702179063434911091340700652204181903833640019102498218557130149710331) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4702179063434911091340700652204181903833640019102498218557130149710331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4702179063434911091340700652204181903833640019102498218557130149710331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH3)) = q11EdgeS003G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 2 3 q11EdgeS003G022082F00AtanH3 q11EdgeS003G022082F00AtanH2 q11EdgeS003G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1566ad32543db6b5 : q11EdgeS003G022082F00AtanH1 = N3.frac (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanH1_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 1 5 = q11EdgeS003G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH1 = N3.frac (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1566ad32543db6b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH2 = N3.frac (4702179063434911091340700652204181903833640019102498218557130149710331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e903886188d1578
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-962968611431324215809 : Int) * (4702179063434911091340700652204181903833640019102498218557130149710331 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-4528050843417360919666409727206019215582599511290579608187318868524753148709600287080822779 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH2) = N3.frac (-4528050843417360919666409727206019215582599511290579608187318868524753148709600287080822779) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-4528050843417360919666409727206019215582599511290579608187318868524753148709600287080822779 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH2)) = N3.frac (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH2)) = q11EdgeS003G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 1 4 q11EdgeS003G022082F00AtanH2 q11EdgeS003G022082F00AtanH1 q11EdgeS003G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ebc01b115781dde6 : q11EdgeS003G022082F00AtanH0 = N3.frac (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanH0_exact : hsum (-q11EdgeS003G022082F00AtanDown ^ 2) 0 6 = q11EdgeS003G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge8 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (-962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082F00AtanH0 = N3.frac (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ebc01b115781dde6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082F00AtanH1 = N3.frac (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1566ad32543db6b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-962968611431324215809 : Int) * (1779007506644095673157232976618634724078544387892152161735241638826281284345607500580147222543 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-571042796132989033150973182527451880586210532976582077738871145438554998409151826978289522663060370363376293927429 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH1) = N3.frac (-571042796132989033150973182527451880586210532976582077738871145438554998409151826978289522663060370363376293927429) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-571042796132989033150973182527451880586210532976582077738871145438554998409151826978289522663060370363376293927429 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH1)) = N3.frac (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082F00AtanDown ^ 2)) * q11EdgeS003G022082F00AtanH1)) = q11EdgeS003G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082F00AtanDown ^ 2) 0 5 q11EdgeS003G022082F00AtanH1 q11EdgeS003G022082F00AtanH0 q11EdgeS003G022082F00AtanH1_exact hBridge33
theorem q11EdgeS003G022082F00AtanP0_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cdc751a82e06bc4 : q11EdgeS003G022082F00AtanP1 = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP1_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP1 = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0cdc751a82e06bc4
  have hBridge2 : q11EdgeS003G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP0 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (962968611431324215809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (962968611431324215809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP0 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 0 q11EdgeS003G022082F00AtanP0 q11EdgeS003G022082F00AtanP1 q11EdgeS003G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6a87ca5f33eab914 : q11EdgeS003G022082F00AtanP2 = N3.frac (927308546601972683162554521741248805524481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP2_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP2 = N3.frac (927308546601972683162554521741248805524481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6a87ca5f33eab914
  have hBridge2 : q11EdgeS003G022082F00AtanP1 = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0cdc751a82e06bc4
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (962968611431324215809 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (927308546601972683162554521741248805524481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP1 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (927308546601972683162554521741248805524481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (927308546601972683162554521741248805524481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (927308546601972683162554521741248805524481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP1 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 1 q11EdgeS003G022082F00AtanP1 q11EdgeS003G022082F00AtanP2 q11EdgeS003G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d176abc89cb2da48 : q11EdgeS003G022082F00AtanP3 = N3.frac (892969023489701036241067614230468110824569777317095714276720129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP3_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP3 = N3.frac (892969023489701036241067614230468110824569777317095714276720129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d176abc89cb2da48
  have hBridge2 : q11EdgeS003G022082F00AtanP2 = N3.frac (927308546601972683162554521741248805524481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6a87ca5f33eab914
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (927308546601972683162554521741248805524481 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (892969023489701036241067614230468110824569777317095714276720129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP2 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (892969023489701036241067614230468110824569777317095714276720129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (892969023489701036241067614230468110824569777317095714276720129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (892969023489701036241067614230468110824569777317095714276720129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP2 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 2 q11EdgeS003G022082F00AtanP2 q11EdgeS003G022082F00AtanP3 q11EdgeS003G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1beca048e900d9a0 : q11EdgeS003G022082F00AtanP4 = N3.frac (859901140601062943472745341677130888349433210032012230102204117148671854265490319361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP4_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP4 = N3.frac (859901140601062943472745341677130888349433210032012230102204117148671854265490319361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1beca048e900d9a0
  have hBridge2 : q11EdgeS003G022082F00AtanP3 = N3.frac (892969023489701036241067614230468110824569777317095714276720129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d176abc89cb2da48
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (892969023489701036241067614230468110824569777317095714276720129 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (859901140601062943472745341677130888349433210032012230102204117148671854265490319361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP3 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (859901140601062943472745341677130888349433210032012230102204117148671854265490319361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (859901140601062943472745341677130888349433210032012230102204117148671854265490319361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (859901140601062943472745341677130888349433210032012230102204117148671854265490319361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP3 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 3 q11EdgeS003G022082F00AtanP3 q11EdgeS003G022082F00AtanP4 q11EdgeS003G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_344cde6c9bf5c347 : q11EdgeS003G022082F00AtanP5 = N3.frac (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP5_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP5 = N3.frac (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_344cde6c9bf5c347
  have hBridge2 : q11EdgeS003G022082F00AtanP4 = N3.frac (859901140601062943472745341677130888349433210032012230102204117148671854265490319361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1beca048e900d9a0
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (859901140601062943472745341677130888349433210032012230102204117148671854265490319361 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP4 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP4 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 4 q11EdgeS003G022082F00AtanP4 q11EdgeS003G022082F00AtanP5 q11EdgeS003G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55c60bae2edd3f83 : q11EdgeS003G022082F00AtanP6 = N3.frac (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanP6_exact : (q11EdgeS003G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G022082F00AtanP6 = N3.frac (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_55c60bae2edd3f83
  have hBridge2 : q11EdgeS003G022082F00AtanP5 = N3.frac (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_344cde6c9bf5c347
  have hBridge3 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31031735553 : Int) * (31031735553 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (962968611431324215809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082F00AtanDown ^ 2) = (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanDown) := pow_two q11EdgeS003G022082F00AtanDown
  have hBridge10 : (q11EdgeS003G022082F00AtanDown ^ 2) = N3.frac (962968611431324215809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828057807332817472942539223036778321682296026188168896443211153664268270748435694675941121260264294978049 : Int) * (962968611431324215809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082F00AtanP5 * (q11EdgeS003G022082F00AtanDown ^ 2)) = N3.frac (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082F00AtanP5 * (q11EdgeS003G022082F00AtanDown ^ 2)) = q11EdgeS003G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082F00AtanDown ^ 2) 5 q11EdgeS003G022082F00AtanP5 q11EdgeS003G022082F00AtanP6 q11EdgeS003G022082F00AtanP5_exact hBridge19
def q11EdgeS003G022082F00AtanSeries : QI := ⟨((316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Rat) / (55 * 2 ^ 494)), ((316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS003G022082F00AtanShifted : QI := ⟨((316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Rat) / (55 * 2 ^ 494)), ((316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS003G022082F00AtanPositive : QI := ⟨((78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Rat) / (1049041748046875 * 2 ^ 494)), ((78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Rat) / (1049041748046875 * 2 ^ 494))⟩
def q11EdgeS003G022082F00AtanValue : QI := ⟨((400876302901 : Rat) / 274877906944), ((1603505211607 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5dbbfa37740a74b3 : q11EdgeS003G022082F00AtanSeries.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8905335e11ebc385 : q11EdgeS003G022082F00AtanSeries.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanSeries_exact : atser q11EdgeS003G022082F00AtanRatio = q11EdgeS003G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082F00AtanRatio q11EdgeS003G022082F00AtanDown q11EdgeS003G022082F00AtanUp q11EdgeS003G022082F00AtanH0 q11EdgeS003G022082F00AtanP6 q11EdgeS003G022082F00AtanSeries
    q11EdgeS003G022082F00AtanDown_exact q11EdgeS003G022082F00AtanUp_exact q11EdgeS003G022082F00AtanH0_exact q11EdgeS003G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00AtanDown = N3.frac (31031735553) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G022082F00AtanUp = N3.frac (124126942213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082F00AtanH0 = N3.frac (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ebc01b115781dde6
  have hBridge7 : q11EdgeS003G022082F00AtanP6 = N3.frac (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_55c60bae2edd3f83
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (31031735553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31031735553 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (31031735553 : Int) * (134873353503973033259058227161716220574375393209248390843333387431656113591112509649758250728503837144909407422752251 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (4185354239081577102938368647111379522494634970219788058541108331794846377795132570521458686986800673626607271284783128467479803 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) = N3.frac (4185354239081577102938368647111379522494634970219788058541108331794846377795132570521458686986800673626607271284783128467479803) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31031735553 : Int) * (797393676912150241028354584808219428438874344794628101975530761755800957170035760069280636177343738134545795843428241793776641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (24744509713572167892197110250483776524111956292663041355486987475622661266604828962023273660798935691771706670381191792276219084660617473 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) = N3.frac (24744509713572167892197110250483776524111956292663041355486987475622661266604828962023273660798935691771706670381191792276219084660617473) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24744509713572167892197110250483776524111956292663041355486987475622661266604828962023273660798935691771706670381191792276219084660617473 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1903423824120935991707470019267982809547073560974080104268229805817127789738832997078713358522995053213208205413937830175093775743124421 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat)) = N3.frac (1903423824120935991707470019267982809547073560974080104268229805817127789738832997078713358522995053213208205413937830175093775743124421) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((4185354239081577102938368647111379522494634970219788058541108331794846377795132570521458686986800673626607271284783128467479803 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (1903423824120935991707470019267982809547073560974080104268229805817127789738832997078713358522995053213208205413937830175093775743124421 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) - ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat))) = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((4185354239081577102938368647111379522494634970219788058541108331794846377795132570521458686986800673626607271284783128467479803 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (1903423824120935991707470019267982809547073560974080104268229805817127789738832997078713358522995053213208205413937830175093775743124421 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (316236425241308327610396625964983958362173839312832298141672550205042409408012075840054473875223022155480099246968463319487355651512109201929855553363 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) + ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat))) = N3.frac (316236425241308327610396625964983958362173839312832298141672550205042409408012075840054473875223022155480099246968463319487355651512109201929855553363) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((124126942213 : Int) * 274877906944 - (31031735553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G022082F00AtanUp - q11EdgeS003G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((316236425241308327610396625964983958362173839312832298141672550205042409408012075840054473875223022155480099246968463319487355651512109201929855553363 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 494 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * ((55 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) + ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F00AtanUp - q11EdgeS003G022082F00AtanDown)) = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082F00AtanSeries.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5dbbfa37740a74b3
  have hBridge52 : q11EdgeS003G022082F00AtanSeries.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8905335e11ebc385
  have hInt53 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) - ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat))) = q11EdgeS003G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanH0) + ((q11EdgeS003G022082F00AtanDown * q11EdgeS003G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G022082F00AtanUp - q11EdgeS003G022082F00AtanDown)) = q11EdgeS003G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fc5ed523991975bd : q11EdgeS003G022082F00AtanShifted.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9dd8ae9598be6fef : q11EdgeS003G022082F00AtanShifted.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanShifted_exact : atanS q11EdgeS003G022082F00AtanReduced = q11EdgeS003G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082F00AtanReduced q11EdgeS003G022082F00AtanRatio q11EdgeS003G022082F00AtanIndex q11EdgeS003G022082F00AtanSeries q11EdgeS003G022082F00AtanShifted
    q11EdgeS003G022082F00AtanIndex_exact q11EdgeS003G022082F00AtanRatio_exact q11EdgeS003G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00AtanSeries.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5dbbfa37740a74b3
  have hBridge5 : q11EdgeS003G022082F00AtanSeries.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8905335e11ebc385
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G022082F00AtanSeries.lo) = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G022082F00AtanSeries.hi) = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G022082F00AtanShifted.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc5ed523991975bd
  have hBridge17 : q11EdgeS003G022082F00AtanShifted.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9dd8ae9598be6fef
  have hInt18 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G022082F00AtanSeries.lo) = q11EdgeS003G022082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G022082F00AtanSeries.hi) = q11EdgeS003G022082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G022082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6681c0eff7e4e5d4 : q11EdgeS003G022082F00AtanPositive.lo = N3.frac (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afff809665bea144 : q11EdgeS003G022082F00AtanPositive.hi = N3.frac (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082F00AtanPositive_exact : atanP q11EdgeS003G022082F00AtanMagnitude = q11EdgeS003G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082F00AtanMagnitude q11EdgeS003G022082F00AtanReduced q11EdgeS003G022082F00AtanShifted q11EdgeS003G022082F00AtanPositive
    q11EdgeS003G022082F00AtanReduced_exact q11EdgeS003G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00AtanMagnitude = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt7 : (1 : Int) * 234947393350000000000 < (2081154874996056609747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846207481646056609746 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082F00AtanShifted.lo = N3.frac (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc5ed523991975bd
  have hBridge24 : q11EdgeS003G022082F00AtanShifted.hi = N3.frac (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9dd8ae9598be6fef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (316236425243866799919917162219717578165939615273757115731291909777233254909127926134213634565331214653992546997742347395541412597838150999662579142483 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Int) * 100000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F00AtanShifted.hi) = N3.frac (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (316236425241098950989743323005896136660054361203782120049965401393572904129372191783183202245544363686042569791115010416891822490192848886598111867053 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Int) * 200000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F00AtanShifted.lo) = N3.frac (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082F00AtanPositive.lo = N3.frac (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6681c0eff7e4e5d4
  have hBridge46 : q11EdgeS003G022082F00AtanPositive.hi = N3.frac (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afff809665bea144
  have hInt47 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082F00AtanShifted.hi) = q11EdgeS003G022082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082F00AtanShifted.lo) = q11EdgeS003G022082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082F00AtanValue_exact : atanI q11EdgeS003G022082F00AtanArgument = q11EdgeS003G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082F00AtanArgument q11EdgeS003G022082F00AtanMagnitude q11EdgeS003G022082F00AtanPositive q11EdgeS003G022082F00AtanValue
    q11EdgeS003G022082F00AtanMagnitude_exact q11EdgeS003G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00AtanArgument = N3.frac (2081154874996056609747) (234947393350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234947393350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234947393349999999999 rfl
  have hInt7 : (0 : Int) * 234947393350000000000 ≤ (2081154874996056609747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2081154874996056609747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082F00AtanPositive.lo = N3.frac (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6681c0eff7e4e5d4
  have hBridge10 : q11EdgeS003G022082F00AtanPositive.hi = N3.frac (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afff809665bea144
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1603505211604 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) ≤ (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51487516294665399010986247713704582348074830996880124855567475074895328631833667345470334081409658270608467891054927398321057295260146277262855750831971890471370752 rfl
  have hInt13 : (78249429360640662899503234943534744234220607982715994374621928438250512449634441653245213561450486279073614091861840446869238782376246149313145639933422121749419577 : Int) * 1099511627776 < ((1603505211604 : Int)+1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2167536913890717465884954673365463531979199580174066799824285168665748129131054250347427064994109983701057487594248932694454786727621126439006649168028109528629247 rfl
  have hBridge14 : (rdn q11EdgeS003G022082F00AtanPositive.lo) = N3.frac (1603505211604) 1099511627776 := root129_rdn_cert (1603505211604 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1603505211607 : Int)-1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) < (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2223409368644213065421616099695763982057406078170286695917328482354504929104764818509186089625662309990622537426727550678332420240933647747709089653512168605220863 rfl
  have hInt17 : (78249429360693455428499496339601890079702445799880054696210585668155672300652713136634467315612572516904043710403371178144936611212799947858643489868011532498397639 : Int) * 1099511627776 ≤ (1603505211607 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51431643839911903411449586287374281897996624498883904959474431761206571831859956777308575056778105944318902841222448780337179661746833755954153310346487831394779136 rfl
  have hBridge18 : (rup q11EdgeS003G022082F00AtanPositive.hi) = N3.frac (1603505211607) 1099511627776 := root129_rup_cert (1603505211607 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082F00AtanValue.lo = N3.frac (400876302901) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G022082F00AtanValue.hi = N3.frac (1603505211607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603505211604 : Int) * 274877906944 = (400876302901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082F00AtanPositive.lo) = q11EdgeS003G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603505211607 : Int) * 1099511627776 = (1603505211607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082F00AtanPositive.hi) = q11EdgeS003G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082F00 : EV := ⟨⟨((345183867015 : Rat) / 549755813888), ((690367734035 : Rat) / 1099511627776)⟩, ⟨((290080300013 : Rat) / 274877906944), ((1160321200053 : Rat) / 1099511627776)⟩, ⟨((400876302901 : Rat) / 274877906944), ((1603505211607 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082F00AtU_exact : edge q11EdgeS003G022082F00U q11EdgeS003G022082Y = q11EdgeS003G022082F00 := by
  refine q11Edge082_exact q11EdgeS003G022082F00U q11EdgeS003G022082Y q11EdgeS003G022082F00LogArgument q11EdgeS003G022082F00AtanArgument q11EdgeS003G022082F00LogValue q11EdgeS003G022082F00AtanValue q11EdgeS003G022082F00
    q11EdgeS003G022082F00LogArgument_exact q11EdgeS003G022082F00AtanArgument_exact q11EdgeS003G022082F00LogValue_exact q11EdgeS003G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082F00U = N3.frac (14568084124972396268229) (5103156446461967605000) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (5103156446461967605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5103156446461967604999 rfl
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (14568084124972396268229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14568084124972396268229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082F00LogValue.lo = N3.frac (290080300013) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G022082F00LogValue.hi = N3.frac (1160321200053) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (290080300013 : Int) * (274877906944 : Int) = (290080300013 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) = N3.frac (290080300013) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1160321200053 : Int) * (1099511627776 : Int) = (1160321200053 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) = N3.frac (1160321200053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082F00AtanValue.lo = N3.frac (400876302901) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G022082F00AtanValue.hi = N3.frac (1603505211607) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((290080300013 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15202393069 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (15202393069) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14568084124972396268229 : Int) * (15202393069 : Int) * (1402744962811246449362332549120000 : Int) = (221469741130089286844446014504801 : Int) * 5103156446461967605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (221469741130089286844446014504801) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (400876302901 : Int) * (2191789004392572577128644608 : Int) = (1030146713994726487122578125 : Int) * 1020631289292393521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.lo) = N3.frac (1030146713994726487122578125) (2191789004392572577128644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((221469741130089286844446014504801 : Int) * 2191789004392572577128644608 + (1030146713994726487122578125 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (880763638086714238602896014504801 : Int) * 1402744962811246449362332549120000 * 2191789004392572577128644608 := rfl
  have hBridge57 : ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.lo)) = N3.frac (880763638086714238602896014504801) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1160321200053 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60809572277 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (60809572277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14568084124972396268229 : Int) * (60809572277 : Int) * (5610979851244985797449330196480000 : Int) = (885878964534925231502756454287433 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (885878964534925231502756454287433) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1603505211607 : Int) * (8767156017570290308514578432 : Int) = (4120586855986615159834609375 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.hi) = N3.frac (4120586855986615159834609375) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((885878964534925231502756454287433 : Int) * 8767156017570290308514578432 + (4120586855986615159834609375 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (3523054552366358933796906454287433 : Int) * 5610979851244985797449330196480000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.hi)) = N3.frac (3523054552366358933796906454287433) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (690367734030 : Int) * 1402744962811246449362332549120000 ≤ (880763638086714238602896014504801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638092879469992604548583523352576 rfl
  have hInt80 : (880763638086714238602896014504801 : Int) * 1099511627776 < ((690367734030 : Int)+1) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 764652083341253844813749025767423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.lo))) = N3.frac (690367734030) 1099511627776 := root129_rdn_cert (690367734030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((690367734035 : Int)-1) * 5610979851244985797449330196480000 < (3523054552366358933796906454287433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1551105211709851071826389010219007 rfl
  have hInt84 : (3523054552366358933796906454287433 : Int) * 1099511627776 ≤ (690367734035 : Int) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4059874639535134725622941186260992 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.hi))) = N3.frac (690367734035) 1099511627776 := root129_rup_cert (690367734035 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082F00.g.lo = N3.frac (345183867015) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (690367734030 : Int) * 549755813888 = (345183867015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.lo))) = q11EdgeS003G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082F00.g.hi = N3.frac (690367734035) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (690367734035 : Int) * 1099511627776 = (690367734035 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082F00AtanValue.hi))) = q11EdgeS003G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082F00.l.lo = N3.frac (290080300013) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (290080300013 : Int) * 274877906944 = (290080300013 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.lo) = q11EdgeS003G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082F00.l.hi = N3.frac (1160321200053) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1160321200053 : Int) * 1099511627776 = (1160321200053 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082F00LogValue.hi) = q11EdgeS003G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082F00.a.lo = N3.frac (400876302901) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (400876302901 : Int) * 274877906944 = (400876302901 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G022082F00AtanValue.lo = q11EdgeS003G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082F00.a.hi = N3.frac (1603505211607) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1603505211607 : Int) * 1099511627776 = (1603505211607 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082F00AtanValue.hi = q11EdgeS003G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082F00_exact : edge (q11EdgeS003G022082X + frequencyEdge 0) q11EdgeS003G022082Y = q11EdgeS003G022082F00 := by
  rw [q11EdgeS003G022082F00U_exact]
  exact q11EdgeS003G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
