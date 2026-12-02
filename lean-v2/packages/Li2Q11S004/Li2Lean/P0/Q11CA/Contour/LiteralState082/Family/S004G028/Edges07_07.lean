/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082P07U : Rat := ((616867096453684121387 : Rat) / 769297289481113455625)
def q11EdgeS004G028082P07LogArgument : Rat := ((853468399542140749530363708802694150803769 : Rat) / 591818319602988075458938758433428844140625)
def q11EdgeS004G028082P07AtanArgument : Rat := ((616867096453684121387 : Rat) / 687708793643750000000)
theorem q11EdgeS004G028082P07U_exact : q11EdgeS004G028082X - pinnedEdge 7 = q11EdgeS004G028082P07U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (36 : Int) * 6154378315848907645000) * (769297289481113455625 : Int) = (616867096453684121387 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 7) = N3.frac (616867096453684121387) (769297289481113455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P07U = N3.frac (616867096453684121387) (769297289481113455625) := rfl
  have hInt9 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (616867096453684121387 : Int) * 769297289481113455625 = (616867096453684121387 : Int) * 769297289481113455625 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 7) = q11EdgeS004G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P07LogArgument_exact : q11EdgeS004G028082P07U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P07LogArgument := by
  have hBridge1 : q11EdgeS004G028082P07U = N3.frac (616867096453684121387) (769297289481113455625) := rfl
  have hInt2 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (616867096453684121387 : Int) * (616867096453684121387 : Int) * (591818319602988075458938758433428844140625 : Int) = (380525014687198829128449646302694150803769 : Int) * 769297289481113455625 * 769297289481113455625 := rfl
  have hBridge6 : (q11EdgeS004G028082P07U * q11EdgeS004G028082P07U) = N3.frac (380525014687198829128449646302694150803769) (591818319602988075458938758433428844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07U ^ 2) = (q11EdgeS004G028082P07U * q11EdgeS004G028082P07U) := pow_two q11EdgeS004G028082P07U
  have hBridge8 : (q11EdgeS004G028082P07U ^ 2) = N3.frac (380525014687198829128449646302694150803769) (591818319602988075458938758433428844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((380525014687198829128449646302694150803769 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 591818319602988075458938758433428844140625) * (591818319602988075458938758433428844140625 : Int) = (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P07U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P07LogArgument = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := rfl
  have hInt23 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 = (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 := rfl
  have hBridge26 : ((q11EdgeS004G028082P07U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P07AtanArgument_exact : q11EdgeS004G028082P07U / q11EdgeS004G028082Y = q11EdgeS004G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P07U = N3.frac (616867096453684121387) (769297289481113455625) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (616867096453684121387 : Int) * 1230875663169781529 * (687708793643750000000 : Int) = (616867096453684121387 : Int) * 769297289481113455625 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P07U / q11EdgeS004G028082Y) = N3.frac (616867096453684121387) (687708793643750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P07AtanArgument = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hInt10 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (616867096453684121387 : Int) * 687708793643750000000 = (616867096453684121387 : Int) * 687708793643750000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P07U / q11EdgeS004G028082Y) = q11EdgeS004G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P07LogK : Int := 1
def q11EdgeS004G028082P07LogDown : Rat := ((396404774131 : Rat) / 549755813888)
def q11EdgeS004G028082P07LogUp : Rat := ((792809548263 : Rat) / 1099511627776)
def q11EdgeS004G028082P07LogY : Rat := ((-153351039757 : Rat) / 946160588019)
theorem q11EdgeS004G028082P07LogK_exact : logRed q11EdgeS004G028082P07LogArgument = q11EdgeS004G028082P07LogK := by
  have hBridge1 : q11EdgeS004G028082P07LogArgument = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := rfl
  have hInt2 : (591818319602988075458938758433428844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-184321325861851643369432579732759955447171 : Int) * 853468399542140749530363708802694150803769 + (265812026721867047465194532013610715730796 : Int) * 591818319602988075458938758433428844140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P07LogArgument.num = (853468399542140749530363708802694150803769 : Int) ∧ q11EdgeS004G028082P07LogArgument.den = (591818319602988075458938758433428844140625 : Nat) := N3.canonical hInt2 (-184321325861851643369432579732759955447171) (265812026721867047465194532013610715730796) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 853468399542140749530363708802694150803769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (853468399542140749530363708802694150803769 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 853468399542140749530363708802694150803769 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 591818319602988075458938758433428844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (591818319602988075458938758433428844140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 591818319602988075458938758433428844140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1183636639205976150917877516866857688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (853468399542140749530363708802694150803769 : Int) * 1 * (1183636639205976150917877516866857688281250 : Int) = (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P07LogArgument / pow2z (1 : Int)) = N3.frac (853468399542140749530363708802694150803769) (1183636639205976150917877516866857688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1183636639205976150917877516866857688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183636639205976150917877516866857688281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (853468399542140749530363708802694150803769 : Int) * 3 ≤ (4 : Int) * 1183636639205976150917877516866857688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2174141358197482355080418941059348300713693 rfl
  have hBridge42 : (q11EdgeS004G028082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1183636639205976150917877516866857688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183636639205976150917877516866857688281249 rfl
  have hInt45 : (2 : Int) * 1183636639205976150917877516866857688281250 ≤ (853468399542140749530363708802694150803769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193131920214469946755336092674367075848807 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 853468399542140749530363708802694150803769 : Int) - (Nat.log2 591818319602988075458938758433428844140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G028082P07LogDown_exact : rdn (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK) = q11EdgeS004G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogArgument = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := rfl
  have hInt10 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1183636639205976150917877516866857688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853468399542140749530363708802694150803769 : Int) * 1 * (1183636639205976150917877516866857688281250 : Int) = (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK) = N3.frac (853468399542140749530363708802694150803769) (1183636639205976150917877516866857688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1183636639205976150917877516866857688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792809548262 : Int) * 1183636639205976150917877516866857688281250 ≤ (853468399542140749530363708802694150803769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714878043882898195906976318826648241200244 rfl
  have hInt18 : (853468399542140749530363708802694150803769 : Int) * 1099511627776 < ((792809548262 : Int)+1) * 1183636639205976150917877516866857688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468758595323077955010901198040209447081005 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK)) = N3.frac (792809548262) 1099511627776 := root129_rdn_cert (792809548262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P07LogDown = N3.frac (396404774131) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792809548262 : Int) * 549755813888 = (396404774131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK)) = q11EdgeS004G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P07LogUp_exact : rup (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK) = q11EdgeS004G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogArgument = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := rfl
  have hInt10 : (591818319602988075458938758433428844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1183636639205976150917877516866857688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853468399542140749530363708802694150803769 : Int) * 1 * (1183636639205976150917877516866857688281250 : Int) = (853468399542140749530363708802694150803769 : Int) * 591818319602988075458938758433428844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK) = N3.frac (853468399542140749530363708802694150803769) (1183636639205976150917877516866857688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1183636639205976150917877516866857688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792809548263 : Int)-1) * 1183636639205976150917877516866857688281250 < (853468399542140749530363708802694150803769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714878043882898195906976318826648241200243 rfl
  have hInt18 : (853468399542140749530363708802694150803769 : Int) * 1099511627776 ≤ (792809548263 : Int) * 1183636639205976150917877516866857688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468758595323077955010901198040209447081006 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK)) = N3.frac (792809548263) 1099511627776 := root129_rup_cert (792809548263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P07LogUp = N3.frac (792809548263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792809548263 : Int) * 1099511627776 = (792809548263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P07LogArgument / pow2z q11EdgeS004G028082P07LogK)) = q11EdgeS004G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P07LogY_exact : logCoordinate q11EdgeS004G028082P07LogDown = q11EdgeS004G028082P07LogY := by
  have hBridge1 : q11EdgeS004G028082P07LogDown = N3.frac (396404774131) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((396404774131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-153351039757 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P07LogDown - (1 : Rat)) = N3.frac (-153351039757) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((396404774131 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (946160588019 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P07LogDown + (1 : Rat)) = N3.frac (946160588019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153351039757 : Int) * 549755813888 * (946160588019 : Int) = (-153351039757 : Int) * 549755813888 * (946160588019 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P07LogDown - (1 : Rat)) / (q11EdgeS004G028082P07LogDown + (1 : Rat))) = N3.frac (-153351039757) (946160588019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P07LogDown = ((q11EdgeS004G028082P07LogDown - (1 : Rat)) / (q11EdgeS004G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P07LogDown = N3.frac (-153351039757) (946160588019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt23 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153351039757 : Int) * 946160588019 = (-153351039757 : Int) * 946160588019 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P07LogDown = q11EdgeS004G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P07LogH0 : Rat := ((74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884 : Rat) / 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795)
def q11EdgeS004G028082P07LogH1 : Rat := ((27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961 : Rat) / 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595)
def q11EdgeS004G028082P07LogH2 : Rat := ((18767175352350875846258205774351330618383852075271161345681574078247011104 : Rat) / 92072216239944989015261730587327705545709599243370449141503807789287461395)
def q11EdgeS004G028082P07LogH3 : Rat := ((2999863784761983869740747250971931526877256585485 : Rat) / 20569743931436807809776327077453538195835176790239)
def q11EdgeS004G028082P07LogH4 : Rat := ((372558048669482787457756 : Rat) / 3282472813841686103262657)
def q11EdgeS004G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P07LogP1 : Rat := ((23516541394552994619049 : Rat) / 895219858320459846344361)
def q11EdgeS004G028082P07LogP2 : Rat := ((553027719161724504935355941877309148633664401 : Rat) / 801418594731304200380895860160527462175396498321)
def q11EdgeS004G028082P07LogP3 : Rat := ((13005299250001922653617830501510213942628128586566590758287907774649 : Rat) / 717445840830740174144896601979176926330204669428860642661068632124317881)
def q11EdgeS004G028082P07LogP4 : Rat := ((305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801 : Rat) / 642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041)
def q11EdgeS004G028082P07LogP5 : Rat := ((7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249 : Rat) / 574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801)
def q11EdgeS004G028082P07LogP6 : Rat := ((169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201 : Rat) / 514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161)
theorem q11EdgeS004G028082P07LogH6_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 6 0 = q11EdgeS004G028082P07LogH6 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P07LogH5_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 5 1 = q11EdgeS004G028082P07LogH5 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 895219858320459846344361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH6)) = q11EdgeS004G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 5 0 q11EdgeS004G028082P07LogH6 q11EdgeS004G028082P07LogH5 q11EdgeS004G028082P07LogH6_exact hBridge32
theorem q11EdgeS004G028082P07LogH4_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 4 2 = q11EdgeS004G028082P07LogH4 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH4 = N3.frac (372558048669482787457756) (3282472813841686103262657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9847418441525058309787971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (1 : Int) * (9847418441525058309787971 : Int) = (23516541394552994619049 : Int) * 895219858320459846344361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH5) = N3.frac (23516541394552994619049) (9847418441525058309787971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9847418441525058309787971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3282472813841686103262657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9847418441525058309787971 + (23516541394552994619049 : Int) * 9) * (3282472813841686103262657 : Int) = (372558048669482787457756 : Int) * 9 * 9847418441525058309787971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH5)) = N3.frac (372558048669482787457756) (3282472813841686103262657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3282472813841686103262657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3282472813841686103262657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372558048669482787457756 : Int) * 3282472813841686103262657 = (372558048669482787457756 : Int) * 3282472813841686103262657 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH5)) = q11EdgeS004G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 4 1 q11EdgeS004G028082P07LogH5 q11EdgeS004G028082P07LogH4 q11EdgeS004G028082P07LogH5_exact hBridge32
theorem q11EdgeS004G028082P07LogH3_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 3 3 = q11EdgeS004G028082P07LogH3 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH3 = N3.frac (2999863784761983869740747250971931526877256585485) (20569743931436807809776327077453538195835176790239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH4 = N3.frac (372558048669482787457756) (3282472813841686103262657) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3282472813841686103262657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2938534847348115401396618153921934027976453827177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (372558048669482787457756 : Int) * (2938534847348115401396618153921934027976453827177 : Int) = (8761276773409781192018442435713928414400394044 : Int) * 895219858320459846344361 * 3282472813841686103262657 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH4) = N3.frac (8761276773409781192018442435713928414400394044) (2938534847348115401396618153921934027976453827177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2938534847348115401396618153921934027976453827177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20569743931436807809776327077453538195835176790239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2938534847348115401396618153921934027976453827177 + (8761276773409781192018442435713928414400394044 : Int) * 7) * (20569743931436807809776327077453538195835176790239 : Int) = (2999863784761983869740747250971931526877256585485 : Int) * 7 * 2938534847348115401396618153921934027976453827177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH4)) = N3.frac (2999863784761983869740747250971931526877256585485) (20569743931436807809776327077453538195835176790239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20569743931436807809776327077453538195835176790239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20569743931436807809776327077453538195835176790239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2999863784761983869740747250971931526877256585485 : Int) * 20569743931436807809776327077453538195835176790239 = (2999863784761983869740747250971931526877256585485 : Int) * 20569743931436807809776327077453538195835176790239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH4)) = q11EdgeS004G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 3 2 q11EdgeS004G028082P07LogH4 q11EdgeS004G028082P07LogH3 q11EdgeS004G028082P07LogH4_exact hBridge32
theorem q11EdgeS004G028082P07LogH2_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 2 4 = q11EdgeS004G028082P07LogH2 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH2 = N3.frac (18767175352350875846258205774351330618383852075271161345681574078247011104) (92072216239944989015261730587327705545709599243370449141503807789287461395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH3 = N3.frac (2999863784761983869740747250971931526877256585485) (20569743931436807809776327077453538195835176790239) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20569743931436807809776327077453538195835176790239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18414443247988997803052346117465541109141919848674089828300761557857492279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (2999863784761983869740747250971931526877256585485 : Int) * (18414443247988997803052346117465541109141919848674089828300761557857492279 : Int) = (70546420872375608641171931377157901848386445319414303476162504077903765 : Int) * 895219858320459846344361 * 20569743931436807809776327077453538195835176790239 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH3) = N3.frac (70546420872375608641171931377157901848386445319414303476162504077903765) (18414443247988997803052346117465541109141919848674089828300761557857492279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18414443247988997803052346117465541109141919848674089828300761557857492279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92072216239944989015261730587327705545709599243370449141503807789287461395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18414443247988997803052346117465541109141919848674089828300761557857492279 + (70546420872375608641171931377157901848386445319414303476162504077903765 : Int) * 5) * (92072216239944989015261730587327705545709599243370449141503807789287461395 : Int) = (18767175352350875846258205774351330618383852075271161345681574078247011104 : Int) * 5 * 18414443247988997803052346117465541109141919848674089828300761557857492279 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH3)) = N3.frac (18767175352350875846258205774351330618383852075271161345681574078247011104) (92072216239944989015261730587327705545709599243370449141503807789287461395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92072216239944989015261730587327705545709599243370449141503807789287461395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92072216239944989015261730587327705545709599243370449141503807789287461395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18767175352350875846258205774351330618383852075271161345681574078247011104 : Int) * 92072216239944989015261730587327705545709599243370449141503807789287461395 = (18767175352350875846258205774351330618383852075271161345681574078247011104 : Int) * 92072216239944989015261730587327705545709599243370449141503807789287461395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH3)) = q11EdgeS004G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 2 3 q11EdgeS004G028082P07LogH3 q11EdgeS004G028082P07LogH2 q11EdgeS004G028082P07LogH3_exact hBridge32
theorem q11EdgeS004G028082P07LogH1_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 1 5 = q11EdgeS004G028082P07LogH1 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH1 = N3.frac (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961) (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH2 = N3.frac (18767175352350875846258205774351330618383852075271161345681574078247011104) (92072216239944989015261730587327705545709599243370449141503807789287461395) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92072216239944989015261730587327705545709599243370449141503807789287461395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (18767175352350875846258205774351330618383852075271161345681574078247011104 : Int) * (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) = (441339056032394054035284931039885941980481140839686497434591223895904227842652518199179352920096 : Int) * 895219858320459846344361 * 92072216239944989015261730587327705545709599243370449141503807789287461395 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH2) = N3.frac (441339056032394054035284931039885941980481140839686497434591223895904227842652518199179352920096) (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 + (441339056032394054035284931039885941980481140839686497434591223895904227842652518199179352920096 : Int) * 3) * (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) = (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961 : Int) * 3 * 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH2)) = N3.frac (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961) (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961 : Int) * 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 = (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961 : Int) * 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH2)) = q11EdgeS004G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 1 4 q11EdgeS004G028082P07LogH2 q11EdgeS004G028082P07LogH1 q11EdgeS004G028082P07LogH2_exact hBridge32
theorem q11EdgeS004G028082P07LogH0_exact : hsum (q11EdgeS004G028082P07LogY ^ 2) 0 6 = q11EdgeS004G028082P07LogH0 := by
  have hBridge1 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt2 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge6 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge8 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P07LogH0 = N3.frac (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884) (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P07LogH1 = N3.frac (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961) (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595) := rfl
  have hInt19 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23516541394552994619049 : Int) * (27916297848557159141665857255749195060010158081300086852611782781718787161375464182365667574067961 : Int) * (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) = (656494773938265138624051926785168368667302235266675819867478977098136990978027179648317723252395612429415918084431189089 : Int) * 895219858320459846344361 * 82424876377574295262891716974127927354089030821381201065531574673468648800598434992499464663443595 := rfl
  have hBridge23 : ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH1) = N3.frac (656494773938265138624051926785168368667302235266675819867478977098136990978027179648317723252395612429415918084431189089) (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 + (656494773938265138624051926785168368667302235266675819867478977098136990978027179648317723252395612429415918084431189089 : Int) * 1) * (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) = (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884 : Int) * 1 * 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH1)) = N3.frac (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884) (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884 : Int) * 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 = (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884 : Int) * 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P07LogY ^ 2) * q11EdgeS004G028082P07LogH1)) = q11EdgeS004G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 0 5 q11EdgeS004G028082P07LogH1 q11EdgeS004G028082P07LogH0 q11EdgeS004G028082P07LogH1_exact hBridge32
theorem q11EdgeS004G028082P07LogP0_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P07LogP0 := by
  have hBridge1 : q11EdgeS004G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P07LogP1_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P07LogP1 := by
  have hBridge1 : q11EdgeS004G028082P07LogP1 = N3.frac (23516541394552994619049) (895219858320459846344361) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23516541394552994619049 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 1 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP0 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23516541394552994619049 : Int) * 895219858320459846344361 = (23516541394552994619049 : Int) * 895219858320459846344361 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP0 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 0 q11EdgeS004G028082P07LogP0 q11EdgeS004G028082P07LogP1 q11EdgeS004G028082P07LogP0_exact hBridge19
theorem q11EdgeS004G028082P07LogP2_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P07LogP2 := by
  have hBridge1 : q11EdgeS004G028082P07LogP2 = N3.frac (553027719161724504935355941877309148633664401) (801418594731304200380895860160527462175396498321) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP1 = N3.frac (23516541394552994619049) (895219858320459846344361) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (801418594731304200380895860160527462175396498321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23516541394552994619049 : Int) * (23516541394552994619049 : Int) * (801418594731304200380895860160527462175396498321 : Int) = (553027719161724504935355941877309148633664401 : Int) * 895219858320459846344361 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP1 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (553027719161724504935355941877309148633664401) (801418594731304200380895860160527462175396498321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (801418594731304200380895860160527462175396498321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (801418594731304200380895860160527462175396498321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553027719161724504935355941877309148633664401 : Int) * 801418594731304200380895860160527462175396498321 = (553027719161724504935355941877309148633664401 : Int) * 801418594731304200380895860160527462175396498321 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP1 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 1 q11EdgeS004G028082P07LogP1 q11EdgeS004G028082P07LogP2 q11EdgeS004G028082P07LogP1_exact hBridge19
theorem q11EdgeS004G028082P07LogP3_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P07LogP3 := by
  have hBridge1 : q11EdgeS004G028082P07LogP3 = N3.frac (13005299250001922653617830501510213942628128586566590758287907774649) (717445840830740174144896601979176926330204669428860642661068632124317881) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP2 = N3.frac (553027719161724504935355941877309148633664401) (801418594731304200380895860160527462175396498321) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (801418594731304200380895860160527462175396498321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717445840830740174144896601979176926330204669428860642661068632124317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553027719161724504935355941877309148633664401 : Int) * (23516541394552994619049 : Int) * (717445840830740174144896601979176926330204669428860642661068632124317881 : Int) = (13005299250001922653617830501510213942628128586566590758287907774649 : Int) * 801418594731304200380895860160527462175396498321 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP2 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (13005299250001922653617830501510213942628128586566590758287907774649) (717445840830740174144896601979176926330204669428860642661068632124317881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717445840830740174144896601979176926330204669428860642661068632124317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717445840830740174144896601979176926330204669428860642661068632124317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13005299250001922653617830501510213942628128586566590758287907774649 : Int) * 717445840830740174144896601979176926330204669428860642661068632124317881 = (13005299250001922653617830501510213942628128586566590758287907774649 : Int) * 717445840830740174144896601979176926330204669428860642661068632124317881 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP2 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 2 q11EdgeS004G028082P07LogP2 q11EdgeS004G028082P07LogP3 q11EdgeS004G028082P07LogP2_exact hBridge19
theorem q11EdgeS004G028082P07LogP4_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P07LogP4 := by
  have hBridge1 : q11EdgeS004G028082P07LogP4 = N3.frac (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801) (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP3 = N3.frac (13005299250001922653617830501510213942628128586566590758287907774649) (717445840830740174144896601979176926330204669428860642661068632124317881) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (717445840830740174144896601979176926330204669428860642661068632124317881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13005299250001922653617830501510213942628128586566590758287907774649 : Int) * (23516541394552994619049 : Int) * (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 : Int) = (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801 : Int) * 717445840830740174144896601979176926330204669428860642661068632124317881 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP3 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801) (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801 : Int) * 642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 = (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801 : Int) * 642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP3 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 3 q11EdgeS004G028082P07LogP3 q11EdgeS004G028082P07LogP4 q11EdgeS004G028082P07LogP3_exact hBridge19
theorem q11EdgeS004G028082P07LogP5_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P07LogP5 := by
  have hBridge1 : q11EdgeS004G028082P07LogP5 = N3.frac (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249) (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP4 = N3.frac (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801) (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305839658161219229167763093475595681055426820433134074214335610427437737920011269094688801 : Int) * (23516541394552994619049 : Int) * (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 : Int) = (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249 : Int) * 642271763981098404645909482915282550811083357049723644666479802650405055589078714227268555819041 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP4 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249) (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249 : Int) * 574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 = (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249 : Int) * 574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP4 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 4 q11EdgeS004G028082P07LogP4 q11EdgeS004G028082P07LogP5 q11EdgeS004G028082P07LogP4_exact hBridge19
theorem q11EdgeS004G028082P07LogP6_exact : (q11EdgeS004G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P07LogP6 := by
  have hBridge1 : q11EdgeS004G028082P07LogP6 = N3.frac (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201) (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161) := rfl
  have hBridge2 : q11EdgeS004G028082P07LogP5 = N3.frac (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249) (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801) := rfl
  have hBridge3 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hInt4 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge8 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge10 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge9.trans hBridge8
  have hInt11 : (574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7192290981244249613487412769563337743535585242077197926232809717372395412016624274549965027651533054618201570249 : Int) * (23516541394552994619049 : Int) * (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 : Int) = (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201 : Int) * 574974437554390739287842116156241536314216940449813462290741435717942360427390000173551675659046183224606709878086777801 * 895219858320459846344361 := rfl
  have hBridge15 : (q11EdgeS004G028082P07LogP5 * (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201) (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201 : Int) * 514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 = (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201 : Int) * 514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 := rfl
  have hBridge19 : (q11EdgeS004G028082P07LogP5 * (q11EdgeS004G028082P07LogY ^ 2)) = q11EdgeS004G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07LogY ^ 2) 5 q11EdgeS004G028082P07LogP5 q11EdgeS004G028082P07LogP6 q11EdgeS004G028082P07LogP5_exact hBridge19
def q11EdgeS004G028082P07LogPositive : QI := ⟨((402540906459 : Rat) / 1099511627776), ((201270453351 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082P07LogPositive_exact : logPos q11EdgeS004G028082P07LogArgument q11EdgeS004G028082P07LogK = q11EdgeS004G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P07LogArgument q11EdgeS004G028082P07LogK q11EdgeS004G028082P07LogDown q11EdgeS004G028082P07LogUp q11EdgeS004G028082P07LogY q11EdgeS004G028082P07LogH0 q11EdgeS004G028082P07LogP6 q11EdgeS004G028082P07LogPositive
    q11EdgeS004G028082P07LogDown_exact q11EdgeS004G028082P07LogUp_exact q11EdgeS004G028082P07LogY_exact q11EdgeS004G028082P07LogH0_exact q11EdgeS004G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07LogDown = N3.frac (396404774131) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P07LogUp = N3.frac (792809548263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P07LogY = N3.frac (-153351039757) (946160588019) := rfl
  have hBridge7 : q11EdgeS004G028082P07LogH0 = N3.frac (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884) (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795) := rfl
  have hBridge8 : q11EdgeS004G028082P07LogP6 = N3.frac (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201) (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (396404774131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396404774130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (946160588019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946160588018 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153351039757 : Int) * 1 < (0 : Int) * 946160588019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153351039756 rfl
  have hBridge16 : q11EdgeS004G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P07LogY) = N3.frac (153351039757) (946160588019) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153351039757) (946160588019))
  have hInt18 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153351039757 : Int) * (74444880926751743347230456833502832195658476259659403480512629894234073245826410535254116099496655792920610352438901006884 : Int) * (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) = (-11416199894703437598910198041715765149608522595689069838418996481651316071384775916312357608071805430188712877301563690220055614687188 : Int) * 946160588019 * 73788386152813478208606404906717663826991174024392727660645150917135936254848383355605798376244260180491194434354469817795 := rfl
  have hBridge22 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0) = N3.frac (-11416199894703437598910198041715765149608522595689069838418996481651316071384775916312357608071805430188712877301563690220055614687188) (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11416199894703437598910198041715765149608522595689069838418996481651316071384775916312357608071805430188712877301563690220055614687188 : Int) * (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) = (-22832399789406875197820396083431530299217045191378139676837992963302632142769551832624715216143610860377425754603127380440111229374376 : Int) * 1 * 69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) = N3.frac (-22832399789406875197820396083431530299217045191378139676837992963302632142769551832624715216143610860377425754603127380440111229374376) (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487015852896642261003600211373156948190921410493735557424327009416848842647873537669826626032650308057176288750056303800876203728618525213410010365084941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153351039757 : Int) * (169137808582100571871307965312432752667518442234887319799102574712179863032967882926736201831579355582870632365255831074587339367073201 : Int) * (487015852896642261003600211373156948190921410493735557424327009416848842647873537669826626032650308057176288750056303800876203728618525213410010365084941059 : Int) = (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 946160588019 * 514728534525327764812392485578485637540559006438413323872244355482788509357885615070691149255846171666278717887578094894195931067072519536330161 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) = N3.frac (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157) (487015852896642261003600211373156948190921410493735557424327009416848842647873537669826626032650308057176288750056303800876203728618525213410010365084941059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (946160588019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153351039757 : Int) * (-153351039757 : Int) * (895219858320459846344361 : Int) = (23516541394552994619049 : Int) * 946160588019 * 946160588019 := rfl
  have hBridge37 : (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) = N3.frac (23516541394552994619049) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P07LogY ^ 2) = (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogY) := pow_two q11EdgeS004G028082P07LogY
  have hBridge39 : (q11EdgeS004G028082P07LogY ^ 2) = N3.frac (23516541394552994619049) (895219858320459846344361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 895219858320459846344361 - (23516541394552994619049 : Int) * 1) * (895219858320459846344361 : Int) = (871703316925906851725312 : Int) * 1 * 895219858320459846344361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2)) = N3.frac (871703316925906851725312) (895219858320459846344361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (487015852896642261003600211373156948190921410493735557424327009416848842647873537669826626032650308057176288750056303800876203728618525213410010365084941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (895219858320459846344361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (474222427507336787681459674052969366068244559933564413830961199785984537320477363361924540955392225223877759406907902330337572049806513076375028181476835328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (871703316925906851725312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 895219858320459846344361 * (474222427507336787681459674052969366068244559933564413830961199785984537320477363361924540955392225223877759406907902330337572049806513076375028181476835328 : Int) = (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 487015852896642261003600211373156948190921410493735557424327009416848842647873537669826626032650308057176288750056303800876203728618525213410010365084941059 * (871703316925906851725312 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))) = N3.frac (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157) (474222427507336787681459674052969366068244559933564413830961199785984537320477363361924540955392225223877759406907902330337572049806513076375028181476835328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (474222427507336787681459674052969366068244559933564413830961199785984537320477363361924540955392225223877759406907902330337572049806513076375028181476835328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * (237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 : Int) = (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 1 * 474222427507336787681459674052969366068244559933564413830961199785984537320477363361924540955392225223877759406907902330337572049806513076375028181476835328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2)))) = N3.frac (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157) (237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792809548263 : Int) * 549755813888 - (396404774131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792809548262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (396404774131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (792809548262 : Int) = (1 : Int) * 1099511627776 * (396404774131 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) / q11EdgeS004G028082P07LogDown) = N3.frac (1) (792809548262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22832399789406875197820396083431530299217045191378139676837992963302632142769551832624715216143610860377425754603127380440111229374376 : Int) * 237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 - (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105) * (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) = (-29854617954692446925412328479177875843513244684428460572417050626452514138447525641902244057661798192921336631070904237721835522017669968493365767737842188413 : Int) * 69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 * 237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) = N3.frac (-29854617954692446925412328479177875843513244684428460572417050626452514138447525641902244057661798192921336631070904237721835522017669968493365767737842188413) (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29854617954692446925412328479177875843513244684428460572417050626452514138447525641902244057661798192921336631070904237721835522017669968493365767737842188413 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) * (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Int) = (3187301180164407347352499080414059716189069369066086244040033014165142224109487378904488870735797778453960858667328983831933355730378827077763341537127730284101287074834963 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogK : Rat) * L2.lo)) = N3.frac (3187301180164407347352499080414059716189069369066086244040033014165142224109487378904488870735797778453960858667328983831933355730378827077763341537127730284101287074834963) (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22832399789406875197820396083431530299217045191378139676837992963302632142769551832624715216143610860377425754603127380440111229374376 : Int) * 237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 + (25937458808285560595609383676217651980705568437692913310927352187608557008103472416402044805325701976089234252032077896595119111648893663280252157 : Int) * 69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105) * (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) = (-29854617934720603643032446820558650412825652659285172875393507377038452953988936745662570297032223692820546109482193863657135541639428252523717647012048027523 : Int) * 69815662831319037733083678813069591649759935098442581852783342276658334590243447035431514571633224613147175598260485257485904989998105 * 237111213753668393840729837026484683034122279966782206915480599892992268660238681680962270477696112611938879703453951165168786024903256538187514090738417664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) = N3.frac (-29854617934720603643032446820558650412825652659285172875393507377038452953988936745662570297032223692820546109482193863657135541639428252523717647012048027523) (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792809548262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29854617934720603643032446820558650412825652659285172875393507377038452953988936745662570297032223692820546109482193863657135541639428252523717647012048027523 : Int) * 792809548262 + (1 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) * (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) = (-29854617934605458943406560856422029211775987893778180130113932300075314057994637200869896569405156873620707844258325945258685102470151285696323700870489980803 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 * 792809548262 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) / q11EdgeS004G028082P07LogDown)) = N3.frac (-29854617934605458943406560856422029211775987893778180130113932300075314057994637200869896569405156873620707844258325945258685102470151285696323700870489980803) (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29854617934605458943406560856422029211775987893778180130113932300075314057994637200869896569405156873620707844258325945258685102470151285696323700870489980803 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640) * (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Int) = (3187301182080051800601195926427225091265929585007084039647719572332066818045963940640705369271987164034767520363428388721874274484322122937637308658913844154455194938922477 : Int) * 91287817295162331628680987255196602968137077787211149662460030958802023434191892447170474133913003355596468685829771198589982619587753767202192924934290800640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) / q11EdgeS004G028082P07LogDown)) + ((q11EdgeS004G028082P07LogK : Rat) * L2.hi)) = N3.frac (3187301182080051800601195926427225091265929585007084039647719572332066818045963940640705369271987164034767520363428388721874274484322122937637308658913844154455194938922477) (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (402540906459 : Int) * 8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 ≤ (3187301180164407347352499080414059716189069369066086244040033014165142224109487378904488870735797778453960858667328983831933355730378827077763341537127730284101287074834963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4296604181455992029241230031418851178761681049834256792530245960426827319215819589345448556692126458015452692068119922071502617108553690008143524666321084908459694686732288 rfl
  have hInt115 : (3187301180164407347352499080414059716189069369066086244040033014165142224109487378904488870735797778453960858667328983831933355730378827077763341537127730284101287074834963 : Int) * 1099511627776 < ((402540906459 : Int)+1) * 8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4409280494062266220869490341276747706596850691042050662767227084808045826287405016898683879479691641540179773850399212315512021752888281503906429264942915091540305313267711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogK : Rat) * L2.lo))) = N3.frac (402540906459) 1099511627776 := root129_rdn_cert (402540906459 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((402540906702 : Int)-1) * 8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 < (3187301182080051800601195926427225091265929585007084039647719572332066818045963940640705369271987164034767520363428388721874274484322122937637308658913844154455194938922477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3745863737577696013139577316124078062498349580003043278251936016530690044094623915338111587278182150175201640230323108031118862331983776373810367406549749754049585743921151 rfl
  have hInt119 : (3187301182080051800601195926427225091265929585007084039647719572332066818045963940640705369271987164034767520363428388721874274484322122937637308658913844154455194938922477 : Int) * 1099511627776 ≤ (402540906702 : Int) * 8705884675518258250110720372695598885358531740876307455297473045234873145503224606244132436171818099555632465918519134387014638861441971512049953931264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4960020937940562236971143056571520822860182160873264177045537028704183101408600690906020848893635949380430825688196026355895776529458195138239586524714250245950414256078848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) / q11EdgeS004G028082P07LogDown)) + ((q11EdgeS004G028082P07LogK : Rat) * L2.hi))) = N3.frac (402540906702) 1099511627776 := root129_rup_cert (402540906702 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P07LogPositive.lo = N3.frac (402540906459) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082P07LogPositive.hi = N3.frac (201270453351) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (402540906459 : Int) * 1099511627776 = (402540906459 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogK : Rat) * L2.lo))) = q11EdgeS004G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (402540906702 : Int) * 549755813888 = (201270453351 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P07LogY * q11EdgeS004G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P07LogY) * q11EdgeS004G028082P07LogP6) / ((1 : Rat) - (q11EdgeS004G028082P07LogY ^ 2))))) + ((q11EdgeS004G028082P07LogUp - q11EdgeS004G028082P07LogDown) / q11EdgeS004G028082P07LogDown)) + ((q11EdgeS004G028082P07LogK : Rat) * L2.hi))) = q11EdgeS004G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P07LogValue : QI := ⟨((402540906459 : Rat) / 1099511627776), ((201270453351 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082P07LogValue_exact : logI q11EdgeS004G028082P07LogArgument = q11EdgeS004G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P07LogArgument q11EdgeS004G028082P07LogK q11EdgeS004G028082P07LogPositive q11EdgeS004G028082P07LogValue q11EdgeS004G028082P07LogK_exact q11EdgeS004G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07LogArgument = N3.frac (853468399542140749530363708802694150803769) (591818319602988075458938758433428844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (591818319602988075458938758433428844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591818319602988075458938758433428844140624 rfl
  have hInt7 : (0 : Int) * 591818319602988075458938758433428844140625 < (853468399542140749530363708802694150803769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853468399542140749530363708802694150803768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P07LogPositive.lo = N3.frac (402540906459) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082P07LogPositive.hi = N3.frac (201270453351) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G028082P07LogValue.lo = N3.frac (402540906459) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082P07LogValue.hi = N3.frac (201270453351) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (402540906459 : Int) * 1099511627776 = (402540906459 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082P07LogPositive.lo = q11EdgeS004G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201270453351 : Int) * 549755813888 = (201270453351 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G028082P07LogPositive.hi = q11EdgeS004G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P07AtanMagnitude : Rat := ((616867096453684121387 : Rat) / 687708793643750000000)
def q11EdgeS004G028082P07AtanReduced : Rat := ((616867096453684121387 : Rat) / 687708793643750000000)
def q11EdgeS004G028082P07AtanRatio : Rat := ((404342004883486485548 : Rat) / 4601436463936052364161)
def q11EdgeS004G028082P07AtanDown : Rat := ((96617380127 : Rat) / 1099511627776)
def q11EdgeS004G028082P07AtanUp : Rat := ((3019293129 : Rat) / 34359738368)
def q11EdgeS004G028082P07AtanIndex : Nat := 3
theorem q11EdgeS004G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P07AtanArgument = q11EdgeS004G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P07AtanArgument = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt5 : (0 : Int) * 687708793643750000000 ≤ (616867096453684121387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616867096453684121387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P07AtanMagnitude = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hInt8 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (616867096453684121387 : Int) * 687708793643750000000 = (616867096453684121387 : Int) * 687708793643750000000 := rfl
  have hBridge11 : q11EdgeS004G028082P07AtanArgument = q11EdgeS004G028082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P07AtanMagnitude = q11EdgeS004G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P07AtanMagnitude = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (616867096453684121387 : Int) * 1 ≤ (1 : Int) * 687708793643750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70841697190065878613 rfl
  have hBridge6 : q11EdgeS004G028082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P07AtanReduced = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hInt8 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (616867096453684121387 : Int) * 687708793643750000000 = (616867096453684121387 : Int) * 687708793643750000000 := rfl
  have hBridge11 : q11EdgeS004G028082P07AtanMagnitude = q11EdgeS004G028082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P07AtanIndex_exact : atIdx q11EdgeS004G028082P07AtanReduced = q11EdgeS004G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P07AtanReduced = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt12 : (1 : Int) * 687708793643750000000 ≤ (616867096453684121387 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4247227977985722971096 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt24 : (3 : Int) * 687708793643750000000 ≤ (616867096453684121387 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2871810390698222971096 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt36 : (5 : Int) * 687708793643750000000 ≤ (616867096453684121387 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1496392803410722971096 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G028082P07AtanIndex]
theorem q11EdgeS004G028082P07AtanRatio_exact : (q11EdgeS004G028082P07AtanReduced - (q11EdgeS004G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P07AtanReduced * ((q11EdgeS004G028082P07AtanIndex : Rat) / 4)) = q11EdgeS004G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P07AtanReduced = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G028082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G028082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((616867096453684121387 : Int) * 4 - (3 : Int) * 687708793643750000000) * (687708793643750000000 : Int) = (101085501220871621387 : Int) * 687708793643750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082P07AtanReduced - ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (101085501220871621387) (687708793643750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (616867096453684121387 : Int) * (3 : Int) * (2750835174575000000000 : Int) = (1850601289361052364161 : Int) * 687708793643750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082P07AtanReduced * ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1850601289361052364161) (2750835174575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2750835174575000000000 + (1850601289361052364161 : Int) * 1) * (2750835174575000000000 : Int) = (4601436463936052364161 : Int) * 1 * 2750835174575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P07AtanReduced * ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4601436463936052364161) (2750835174575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (687708793643750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2750835174575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4601436463936052364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4601436463936052364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (101085501220871621387 : Int) * 2750835174575000000000 * (4601436463936052364161 : Int) = (404342004883486485548 : Int) * 687708793643750000000 * (4601436463936052364161 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P07AtanReduced - ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P07AtanReduced * ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (404342004883486485548) (4601436463936052364161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P07AtanRatio = N3.frac (404342004883486485548) (4601436463936052364161) := rfl
  have hInt35 : (4601436463936052364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4601436463936052364161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (404342004883486485548 : Int) * 4601436463936052364161 = (404342004883486485548 : Int) * 4601436463936052364161 := rfl
  have hBridge38 : ((q11EdgeS004G028082P07AtanReduced - ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P07AtanReduced * ((q11EdgeS004G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P07AtanDown_exact : rdn q11EdgeS004G028082P07AtanRatio = q11EdgeS004G028082P07AtanDown := by
  have hBridge1 : q11EdgeS004G028082P07AtanRatio = N3.frac (404342004883486485548) (4601436463936052364161) := rfl
  have hInt2 : 0 < (4601436463936052364161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96617380127 : Int) * 4601436463936052364161 ≤ (404342004883486485548 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305269059058610952801 rfl
  have hInt4 : (404342004883486485548 : Int) * 1099511627776 < ((96617380127 : Int)+1) * 4601436463936052364161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3296167404877441411359 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P07AtanRatio) = N3.frac (96617380127) 1099511627776 := root129_rdn_cert (96617380127 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96617380127 : Int) * 1099511627776 = (96617380127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P07AtanRatio) = q11EdgeS004G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P07AtanUp_exact : rup q11EdgeS004G028082P07AtanRatio = q11EdgeS004G028082P07AtanUp := by
  have hBridge1 : q11EdgeS004G028082P07AtanRatio = N3.frac (404342004883486485548) (4601436463936052364161) := rfl
  have hInt2 : 0 < (4601436463936052364161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96617380128 : Int)-1) * 4601436463936052364161 < (404342004883486485548 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305269059058610952800 rfl
  have hInt4 : (404342004883486485548 : Int) * 1099511627776 ≤ (96617380128 : Int) * 4601436463936052364161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296167404877441411360 rfl
  have hBridge5 : (rup q11EdgeS004G028082P07AtanRatio) = N3.frac (96617380128) 1099511627776 := root129_rup_cert (96617380128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P07AtanUp = N3.frac (3019293129) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96617380128 : Int) * 34359738368 = (3019293129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P07AtanRatio) = q11EdgeS004G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P07AtanH0 : Rat := ((8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G028082P07AtanH1 : Rat := ((2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G028082P07AtanH2 : Rat := ((1217712034025847922193620044737855119231251829224116416917855209333858609413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G028082P07AtanH3 : Rat := ((143825189745026319699014575840503099938504258628799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G028082P07AtanH4 : Rat := ((13214169752477473990942775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P07AtanP1 : Rat := ((9334918142605214536129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P07AtanP2 : Rat := ((87140696729139988470591717739377840646304641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P07AtanP3 : Rat := ((813451270856107754780681785079595007051761058873511966860834874689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P07AtanP4 : Rat := ((7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P07AtanP5 : Rat := ((70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P07AtanP6 : Rat := ((661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P07AtanH6_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 6 0 = q11EdgeS004G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P07AtanH5_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 5 1 = q11EdgeS004G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9334918142605214536129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH6)) = q11EdgeS004G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 5 0 q11EdgeS004G028082P07AtanH6 q11EdgeS004G028082P07AtanH5 q11EdgeS004G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a9ca37bce0cd163 : q11EdgeS004G028082P07AtanH4 = N3.frac (13214169752477473990942775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanH4_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 4 2 = q11EdgeS004G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH4 = N3.frac (13214169752477473990942775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a9ca37bce0cd163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9334918142605214536129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9334918142605214536129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH5) = N3.frac (-9334918142605214536129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9334918142605214536129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13214169752477473990942775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH5)) = N3.frac (13214169752477473990942775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13214169752477473990942775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13214169752477473990942775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH5)) = q11EdgeS004G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 4 1 q11EdgeS004G028082P07AtanH5 q11EdgeS004G028082P07AtanH4 q11EdgeS004G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f7663fff20bfb67 : q11EdgeS004G028082P07AtanH3 = N3.frac (143825189745026319699014575840503099938504258628799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanH3_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 3 3 = q11EdgeS004G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH3 = N3.frac (143825189745026319699014575840503099938504258628799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f7663fff20bfb67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH4 = N3.frac (13214169752477473990942775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a9ca37bce0cd163
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9334918142605214536129 : Int) * (13214169752477473990942775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-123353192961867029021460371201274143919009017975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH4) = N3.frac (-123353192961867029021460371201274143919009017975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-123353192961867029021460371201274143919009017975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143825189745026319699014575840503099938504258628799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH4)) = N3.frac (143825189745026319699014575840503099938504258628799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143825189745026319699014575840503099938504258628799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143825189745026319699014575840503099938504258628799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH4)) = q11EdgeS004G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 3 2 q11EdgeS004G028082P07AtanH4 q11EdgeS004G028082P07AtanH3 q11EdgeS004G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a2cdc0fde99de48 : q11EdgeS004G028082P07AtanH2 = N3.frac (1217712034025847922193620044737855119231251829224116416917855209333858609413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanH2_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 2 4 = q11EdgeS004G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH2 = N3.frac (1217712034025847922193620044737855119231251829224116416917855209333858609413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a2cdc0fde99de48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH3 = N3.frac (143825189745026319699014575840503099938504258628799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f7663fff20bfb67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9334918142605214536129 : Int) * (143825189745026319699014575840503099938504258628799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1342596373114483641521024655397482447438902262137504212083577632385379071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH3) = N3.frac (-1342596373114483641521024655397482447438902262137504212083577632385379071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1342596373114483641521024655397482447438902262137504212083577632385379071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217712034025847922193620044737855119231251829224116416917855209333858609413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH3)) = N3.frac (1217712034025847922193620044737855119231251829224116416917855209333858609413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217712034025847922193620044737855119231251829224116416917855209333858609413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217712034025847922193620044737855119231251829224116416917855209333858609413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH3)) = q11EdgeS004G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 2 3 q11EdgeS004G028082P07AtanH3 q11EdgeS004G028082P07AtanH2 q11EdgeS004G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_23e16bf45bcc4b04 : q11EdgeS004G028082P07AtanH1 = N3.frac (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanH1_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 1 5 = q11EdgeS004G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH1 = N3.frac (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23e16bf45bcc4b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH2 = N3.frac (1217712034025847922193620044737855119231251829224116416917855209333858609413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a2cdc0fde99de48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9334918142605214536129 : Int) * (1217712034025847922193620044737855119231251829224116416917855209333858609413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11367242158896586089629882806904565626178683007386840187110378660584677776286883100035561787982277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH2) = N3.frac (-11367242158896586089629882806904565626178683007386840187110378660584677776286883100035561787982277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11367242158896586089629882806904565626178683007386840187110378660584677776286883100035561787982277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH2)) = N3.frac (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH2)) = q11EdgeS004G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 1 4 q11EdgeS004G028082P07AtanH2 q11EdgeS004G028082P07AtanH1 q11EdgeS004G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee54eb8990e4303d : q11EdgeS004G028082P07AtanH0 = N3.frac (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanH0_exact : hsum (-q11EdgeS004G028082P07AtanDown ^ 2) 0 6 = q11EdgeS004G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge8 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (-9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P07AtanH0 = N3.frac (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee54eb8990e4303d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P07AtanH1 = N3.frac (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23e16bf45bcc4b04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9334918142605214536129 : Int) * (2455697784329754559076620187818928126739945040314547109101722678374079105500352952176485648623763003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22923737799695253139347698049958339194838737715386093953856247186692739149145344506448481631537870071786356839107077035387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH1) = N3.frac (-22923737799695253139347698049958339194838737715386093953856247186692739149145344506448481631537870071786356839107077035387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22923737799695253139347698049958339194838737715386093953856247186692739149145344506448481631537870071786356839107077035387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH1)) = N3.frac (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P07AtanDown ^ 2)) * q11EdgeS004G028082P07AtanH1)) = q11EdgeS004G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P07AtanDown ^ 2) 0 5 q11EdgeS004G028082P07AtanH1 q11EdgeS004G028082P07AtanH0 q11EdgeS004G028082P07AtanH1_exact hBridge33
theorem q11EdgeS004G028082P07AtanP0_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a92c60fff2a4109d : q11EdgeS004G028082P07AtanP1 = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP1_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP1 = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a92c60fff2a4109d
  have hBridge2 : q11EdgeS004G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP0 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9334918142605214536129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9334918142605214536129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP0 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 0 q11EdgeS004G028082P07AtanP0 q11EdgeS004G028082P07AtanP1 q11EdgeS004G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7553a9ba025ef46c : q11EdgeS004G028082P07AtanP2 = N3.frac (87140696729139988470591717739377840646304641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP2_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP2 = N3.frac (87140696729139988470591717739377840646304641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7553a9ba025ef46c
  have hBridge2 : q11EdgeS004G028082P07AtanP1 = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a92c60fff2a4109d
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9334918142605214536129 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87140696729139988470591717739377840646304641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP1 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (87140696729139988470591717739377840646304641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87140696729139988470591717739377840646304641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87140696729139988470591717739377840646304641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP1 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 1 q11EdgeS004G028082P07AtanP1 q11EdgeS004G028082P07AtanP2 q11EdgeS004G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_27ce4cc7e2ad60c5 : q11EdgeS004G028082P07AtanP3 = N3.frac (813451270856107754780681785079595007051761058873511966860834874689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP3_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP3 = N3.frac (813451270856107754780681785079595007051761058873511966860834874689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27ce4cc7e2ad60c5
  have hBridge2 : q11EdgeS004G028082P07AtanP2 = N3.frac (87140696729139988470591717739377840646304641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7553a9ba025ef46c
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87140696729139988470591717739377840646304641 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (813451270856107754780681785079595007051761058873511966860834874689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP2 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (813451270856107754780681785079595007051761058873511966860834874689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (813451270856107754780681785079595007051761058873511966860834874689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (813451270856107754780681785079595007051761058873511966860834874689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP2 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 2 q11EdgeS004G028082P07AtanP2 q11EdgeS004G028082P07AtanP3 q11EdgeS004G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27c98e8206f57649 : q11EdgeS004G028082P07AtanP4 = N3.frac (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP4_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP4 = N3.frac (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c98e8206f57649
  have hBridge2 : q11EdgeS004G028082P07AtanP3 = N3.frac (813451270856107754780681785079595007051761058873511966860834874689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27ce4cc7e2ad60c5
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (813451270856107754780681785079595007051761058873511966860834874689 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP3 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP3 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 3 q11EdgeS004G028082P07AtanP3 q11EdgeS004G028082P07AtanP4 q11EdgeS004G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e951017518970d27 : q11EdgeS004G028082P07AtanP5 = N3.frac (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP5_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP5 = N3.frac (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e951017518970d27
  have hBridge2 : q11EdgeS004G028082P07AtanP4 = N3.frac (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27c98e8206f57649
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7593501026439948685163798418184486354027409007063492995841988665309453306820568978138881 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP4 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP4 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 4 q11EdgeS004G028082P07AtanP4 q11EdgeS004G028082P07AtanP5 q11EdgeS004G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aca5c6cec1508ac8 : q11EdgeS004G028082P07AtanP6 = N3.frac (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanP6_exact : (q11EdgeS004G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P07AtanP6 = N3.frac (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aca5c6cec1508ac8
  have hBridge2 : q11EdgeS004G028082P07AtanP5 = N3.frac (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e951017518970d27
  have hBridge3 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (96617380127 : Int) * (96617380127 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9334918142605214536129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P07AtanDown ^ 2) = (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanDown) := pow_two q11EdgeS004G028082P07AtanDown
  have hBridge10 : (q11EdgeS004G028082P07AtanDown ^ 2) = N3.frac (9334918142605214536129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70884710497605595855996527003307236093207082972388035725936998955084531413797358310117037408419272406154131649 : Int) * (9334918142605214536129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P07AtanP5 * (q11EdgeS004G028082P07AtanDown ^ 2)) = N3.frac (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P07AtanP5 * (q11EdgeS004G028082P07AtanDown ^ 2)) = q11EdgeS004G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P07AtanDown ^ 2) 5 q11EdgeS004G028082P07AtanP5 q11EdgeS004G028082P07AtanP6 q11EdgeS004G028082P07AtanP5_exact hBridge19
def q11EdgeS004G028082P07AtanSeries : QI := ⟨((13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273 : Rat) / (45045 * 2 ^ 520)), ((13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G028082P07AtanShifted : QI := ⟨((10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G028082P07AtanPositive : QI := ⟨((10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G028082P07AtanValue : QI := ⟨((401953397633 : Rat) / 549755813888), ((200976698817 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fa5a913237b0e2e4 : q11EdgeS004G028082P07AtanSeries.lo = N3.frac (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19b9b3073e6f05b5 : q11EdgeS004G028082P07AtanSeries.hi = N3.frac (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanSeries_exact : atser q11EdgeS004G028082P07AtanRatio = q11EdgeS004G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P07AtanRatio q11EdgeS004G028082P07AtanDown q11EdgeS004G028082P07AtanUp q11EdgeS004G028082P07AtanH0 q11EdgeS004G028082P07AtanP6 q11EdgeS004G028082P07AtanSeries
    q11EdgeS004G028082P07AtanDown_exact q11EdgeS004G028082P07AtanUp_exact q11EdgeS004G028082P07AtanH0_exact q11EdgeS004G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07AtanDown = N3.frac (96617380127) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P07AtanUp = N3.frac (3019293129) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G028082P07AtanH0 = N3.frac (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ee54eb8990e4303d
  have hBridge7 : q11EdgeS004G028082P07AtanP6 = N3.frac (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aca5c6cec1508ac8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (96617380127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96617380127 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (96617380127 : Int) * (8924572089771443010018412232940477805357591834437873378004378423226651271139209394885272667484139715853618134046462987512453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (862268774068262277848266003978997015085241167433195261528142590787246251740924738439880038868358399670206791545467555144326725647221531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) = N3.frac (862268774068262277848266003978997015085241167433195261528142590787246251740924738439880038868358399670206791545467555144326725647221531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (96617380127 : Int) * (661702970057416781499308826873347194979697613142863770690864471052116076034705711586370691407208815649484406246940738628826332846721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) = N3.frac (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat)) = N3.frac (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((862268774068262277848266003978997015085241167433195261528142590787246251740924738439880038868358399670206791545467555144326725647221531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) - ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat))) = N3.frac (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((862268774068262277848266003978997015085241167433195261528142590787246251740924738439880038868358399670206791545467555144326725647221531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63932007389202336193787621913788618822202630336538660090215814005881086545972796580918405284022106689671701269919566774943466560519068882513567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13551446797441702779160638865960748780331871859166544841318137772520293102473915719270823212686313237399632791680864171624832476536795977913141668028248085890583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) + ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat))) = N3.frac (13551446797441702779160638865960748780331871859166544841318137772520293102473915719270823212686313237399632791680864171624832476536795977913141668028248085890583) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3019293129 : Int) * 1099511627776 - (96617380127 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082P07AtanUp - q11EdgeS004G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13551446797441702779160638865960748780331871859166544841318137772520293102473915719270823212686313237399632791680864171624832476536795977913141668028248085890583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) + ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P07AtanUp - q11EdgeS004G028082P07AtanDown)) = N3.frac (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P07AtanSeries.lo = N3.frac (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa5a913237b0e2e4
  have hBridge52 : q11EdgeS004G028082P07AtanSeries.hi = N3.frac (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b9b3073e6f05b5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) - ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat))) = q11EdgeS004G028082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanH0) + ((q11EdgeS004G028082P07AtanDown * q11EdgeS004G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P07AtanUp - q11EdgeS004G028082P07AtanDown)) = q11EdgeS004G028082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7ad05b97e593e972 : q11EdgeS004G028082P07AtanShifted.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a41887ca73e4d5f : q11EdgeS004G028082P07AtanShifted.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanShifted_exact : atanS q11EdgeS004G028082P07AtanReduced = q11EdgeS004G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P07AtanReduced q11EdgeS004G028082P07AtanRatio q11EdgeS004G028082P07AtanIndex q11EdgeS004G028082P07AtanSeries q11EdgeS004G028082P07AtanShifted
    q11EdgeS004G028082P07AtanIndex_exact q11EdgeS004G028082P07AtanRatio_exact q11EdgeS004G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P07AtanSeries.lo = N3.frac (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa5a913237b0e2e4
  have hBridge9 : q11EdgeS004G028082P07AtanSeries.hi = N3.frac (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19b9b3073e6f05b5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13551446797441259730349431693770925832112009304038106977089905559605867906882854963341059621206007472851014518481504746735031933939045619689877270880892266871273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G028082P07AtanSeries.lo) = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13551446797582321942609622736023332827547905035408990444654481398010743827720240589245959555044632425812127787521758575737196237865121431977615208839869926868503 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G028082P07AtanSeries.hi) = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P07AtanShifted.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad05b97e593e972
  have hBridge21 : q11EdgeS004G028082P07AtanShifted.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a41887ca73e4d5f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G028082P07AtanSeries.lo) = q11EdgeS004G028082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G028082P07AtanSeries.hi) = q11EdgeS004G028082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cfdd955aa6c67cf6 : q11EdgeS004G028082P07AtanPositive.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_881681b707620ef3 : q11EdgeS004G028082P07AtanPositive.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P07AtanPositive_exact : atanP q11EdgeS004G028082P07AtanMagnitude = q11EdgeS004G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P07AtanMagnitude q11EdgeS004G028082P07AtanReduced q11EdgeS004G028082P07AtanShifted q11EdgeS004G028082P07AtanPositive
    q11EdgeS004G028082P07AtanReduced_exact q11EdgeS004G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07AtanMagnitude = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hInt5 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (616867096453684121387 : Int) * 1 ≤ (1 : Int) * 687708793643750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70841697190065878613 rfl
  have hBridge8 : q11EdgeS004G028082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P07AtanShifted.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad05b97e593e972
  have hBridge10 : q11EdgeS004G028082P07AtanShifted.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a41887ca73e4d5f
  have hBridge11 : q11EdgeS004G028082P07AtanPositive.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfdd955aa6c67cf6
  have hBridge12 : q11EdgeS004G028082P07AtanPositive.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881681b707620ef3
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G028082P07AtanShifted.lo = q11EdgeS004G028082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G028082P07AtanShifted.hi = q11EdgeS004G028082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G028082P07AtanValue_exact : atanI q11EdgeS004G028082P07AtanArgument = q11EdgeS004G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P07AtanArgument q11EdgeS004G028082P07AtanMagnitude q11EdgeS004G028082P07AtanPositive q11EdgeS004G028082P07AtanValue
    q11EdgeS004G028082P07AtanMagnitude_exact q11EdgeS004G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07AtanArgument = N3.frac (616867096453684121387) (687708793643750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (687708793643750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687708793643749999999 rfl
  have hInt7 : (0 : Int) * 687708793643750000000 ≤ (616867096453684121387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616867096453684121387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P07AtanPositive.lo = N3.frac (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfdd955aa6c67cf6
  have hBridge10 : q11EdgeS004G028082P07AtanPositive.hi = N3.frac (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_881681b707620ef3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (803906795266 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12284549576448127871365156687588974350549531621243497451072267588509045750468010213449614143584182543807065330107050433403806189642656567690431240826908588151779390051355459584 rfl
  have hInt13 : (10780782798898279291184890634102213613851502053978365933456912529552535749150408412019978358513459798516847992448829356166706730405551625624210168739539790722500678075586419609 : Int) * 1099511627776 < ((803906795266 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2460438416820043182109256301770946030610332475157487893155218379079988935436846319022075987297852732079103738545543906457212942468284185318287111699435603848220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P07AtanPositive.lo) = N3.frac (803906795266) 1099511627776 := root129_rdn_cert (803906795266 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((803906795268 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12331006627686450799992597947944090777482422039964620075480685756760140852912806889162697569799073004080197254257254802460630049740418725566588027585419929457545094519718936575 rfl
  have hInt17 : (10780782798911732032084434725093491180069074799503553821249550039370837285416780370672894916796950805501086008438805422681355211784048791295833305062867930800806752079968232551 : Int) * 1099511627776 ≤ (803906795268 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2413981365581720253481815041415829603677442056436365268746800210828893832992049643308992561082962271805971814395339537400389082370522027442130324940924262542454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G028082P07AtanPositive.hi) = N3.frac (803906795268) 1099511627776 := root129_rup_cert (803906795268 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P07AtanValue.lo = N3.frac (401953397633) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G028082P07AtanValue.hi = N3.frac (200976698817) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803906795266 : Int) * 549755813888 = (401953397633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P07AtanPositive.lo) = q11EdgeS004G028082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (803906795268 : Int) * 274877906944 = (200976698817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P07AtanPositive.hi) = q11EdgeS004G028082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P07 : EV := ⟨⟨((-1614009175 : Rat) / 1099511627776), ((-1614009075 : Rat) / 1099511627776)⟩, ⟨((402540906459 : Rat) / 2199023255552), ((201270453351 : Rat) / 1099511627776)⟩, ⟨((401953397633 : Rat) / 549755813888), ((200976698817 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G028082P07AtU_exact : edge q11EdgeS004G028082P07U q11EdgeS004G028082Y = q11EdgeS004G028082P07 := by
  refine q11Edge082_exact q11EdgeS004G028082P07U q11EdgeS004G028082Y q11EdgeS004G028082P07LogArgument q11EdgeS004G028082P07AtanArgument q11EdgeS004G028082P07LogValue q11EdgeS004G028082P07AtanValue q11EdgeS004G028082P07
    q11EdgeS004G028082P07LogArgument_exact q11EdgeS004G028082P07AtanArgument_exact q11EdgeS004G028082P07LogValue_exact q11EdgeS004G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P07U = N3.frac (616867096453684121387) (769297289481113455625) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (769297289481113455625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769297289481113455624 rfl
  have hInt18 : (0 : Int) * 769297289481113455625 ≤ (616867096453684121387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616867096453684121387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P07LogValue.lo = N3.frac (402540906459) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082P07LogValue.hi = N3.frac (201270453351) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (402540906459 : Int) * (2199023255552 : Int) = (402540906459 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) = N3.frac (402540906459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (201270453351 : Int) * (1099511627776 : Int) = (201270453351 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) = N3.frac (201270453351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P07AtanValue.lo = N3.frac (401953397633) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G028082P07AtanValue.hi = N3.frac (200976698817) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((402540906459 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1796482349093 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1796482349093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1691702630002087476006360186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (616867096453684121387 : Int) * (-1796482349093 : Int) * (1691702630002087476006360186880000 : Int) = (-1108190850515292660063511521351991 : Int) * 769297289481113455625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1108190850515292660063511521351991) (1691702630002087476006360186880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (401953397633 : Int) * (5286570718756523362519875584 : Int) = (3455336077339962333690546875 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.lo) = N3.frac (3455336077339962333690546875) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1691702630002087476006360186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1691702630002087476006360186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1108190850515292660063511521351991 : Int) * 5286570718756523362519875584 + (3455336077339962333690546875 : Int) * 1691702630002087476006360186880000) * (1691702630002087476006360186880000 : Int) = (-2483305766504713282536521351991 : Int) * 1691702630002087476006360186880000 * 5286570718756523362519875584 := rfl
  have hBridge57 : ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.lo)) = N3.frac (-2483305766504713282536521351991) (1691702630002087476006360186880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((201270453351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-898241174425 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-898241174425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (769297289481113455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (33834052600041749520127203737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (616867096453684121387 : Int) * (-898241174425 : Int) * (33834052600041749520127203737600 : Int) = (-22163817007307879112505325597099 : Int) * 769297289481113455625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (-22163817007307879112505325597099) (33834052600041749520127203737600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (200976698817 : Int) * (2643285359378261681259937792 : Int) = (1727668038674279346805546875 : Int) * 1230875663169781529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.hi) = N3.frac (1727668038674279346805546875) (2643285359378261681259937792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (33834052600041749520127203737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2643285359378261681259937792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (33834052600041749520127203737600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-22163817007307879112505325597099 : Int) * 2643285359378261681259937792 + (1727668038674279346805546875 : Int) * 33834052600041749520127203737600) * (33834052600041749520127203737600 : Int) = (-49666112277103473394325597099 : Int) * 33834052600041749520127203737600 * 2643285359378261681259937792 := rfl
  have hBridge77 : ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.hi)) = N3.frac (-49666112277103473394325597099) (33834052600041749520127203737600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1691702630002087476006360186880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1614009175 : Int) * 1691702630002087476006360186880000 ≤ (-2483305766504713282536521351991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599874776168958914082829955497984 rfl
  have hInt80 : (-2483305766504713282536521351991 : Int) * 1099511627776 < ((-1614009175 : Int)+1) * 1691702630002087476006360186880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091827853833128561923530231382015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.lo))) = N3.frac (-1614009175) 1099511627776 := root129_rdn_cert (-1614009175 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (33834052600041749520127203737600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1614009075 : Int)-1) * 33834052600041749520127203737600 < (-49666112277103473394325597099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19225163698225506318922889035775 rfl
  have hInt84 : (-49666112277103473394325597099 : Int) * 1099511627776 ≤ (-1614009075 : Int) * 33834052600041749520127203737600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14608888901816243201204314701824 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.hi))) = N3.frac (-1614009075) 1099511627776 := root129_rup_cert (-1614009075 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P07.g.lo = N3.frac (-1614009175) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1614009175 : Int) * 1099511627776 = (-1614009175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.lo))) = q11EdgeS004G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P07.g.hi = N3.frac (-1614009075) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1614009075 : Int) * 1099511627776 = (-1614009075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P07AtanValue.hi))) = q11EdgeS004G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P07.l.lo = N3.frac (402540906459) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (402540906459 : Int) * 2199023255552 = (402540906459 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.lo) = q11EdgeS004G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P07.l.hi = N3.frac (201270453351) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (201270453351 : Int) * 1099511627776 = (201270453351 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P07LogValue.hi) = q11EdgeS004G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P07.a.lo = N3.frac (401953397633) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401953397633 : Int) * 549755813888 = (401953397633 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G028082P07AtanValue.lo = q11EdgeS004G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P07.a.hi = N3.frac (200976698817) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (200976698817 : Int) * 274877906944 = (200976698817 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G028082P07AtanValue.hi = q11EdgeS004G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P07_exact : edge (q11EdgeS004G028082X - pinnedEdge 7) q11EdgeS004G028082Y = q11EdgeS004G028082P07 := by
  rw [q11EdgeS004G028082P07U_exact]
  exact q11EdgeS004G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
