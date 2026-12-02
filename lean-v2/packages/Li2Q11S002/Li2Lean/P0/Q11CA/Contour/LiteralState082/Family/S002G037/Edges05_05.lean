/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082P05U : Rat := ((3807570436285080045037 : Rat) / 2520415103116387002500)
def q11EdgeS002G037082P05LogArgument : Rat := ((14765239732903767498359755084342297948331369 : Rat) / 6352492292017187726801343449350935006250000)
def q11EdgeS002G037082P05AtanArgument : Rat := ((3807570436285080045037 : Rat) / 517346214475000000000)
theorem q11EdgeS002G037082P05U_exact : q11EdgeS002G037082X - pinnedEdge 5 = q11EdgeS002G037082P05U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (28 : Int) * 5040830206232774005000) * (2520415103116387002500 : Int) = (3807570436285080045037 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 5) = N3.frac (3807570436285080045037) (2520415103116387002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P05U = N3.frac (3807570436285080045037) (2520415103116387002500) := rfl
  have hInt9 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3807570436285080045037 : Int) * 2520415103116387002500 = (3807570436285080045037 : Int) * 2520415103116387002500 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 5) = q11EdgeS002G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P05LogArgument_exact : q11EdgeS002G037082P05U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P05LogArgument := by
  have hBridge1 : q11EdgeS002G037082P05U = N3.frac (3807570436285080045037) (2520415103116387002500) := rfl
  have hInt2 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3807570436285080045037 : Int) * (3807570436285080045037 : Int) * (6352492292017187726801343449350935006250000 : Int) = (14497592627272154798834130084342297948331369 : Int) * 2520415103116387002500 * 2520415103116387002500 := rfl
  have hBridge6 : (q11EdgeS002G037082P05U * q11EdgeS002G037082P05U) = N3.frac (14497592627272154798834130084342297948331369) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05U ^ 2) = (q11EdgeS002G037082P05U * q11EdgeS002G037082P05U) := pow_two q11EdgeS002G037082P05U
  have hBridge8 : (q11EdgeS002G037082P05U ^ 2) = N3.frac (14497592627272154798834130084342297948331369) (6352492292017187726801343449350935006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14497592627272154798834130084342297948331369 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 6352492292017187726801343449350935006250000) * (6352492292017187726801343449350935006250000 : Int) = (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P05U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P05LogArgument = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := rfl
  have hInt23 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 = (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 := rfl
  have hBridge26 : ((q11EdgeS002G037082P05U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P05AtanArgument_exact : q11EdgeS002G037082P05U / q11EdgeS002G037082Y = q11EdgeS002G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P05U = N3.frac (3807570436285080045037) (2520415103116387002500) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3807570436285080045037 : Int) * 1008166041246554801 * (517346214475000000000 : Int) = (3807570436285080045037 : Int) * 2520415103116387002500 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P05U / q11EdgeS002G037082Y) = N3.frac (3807570436285080045037) (517346214475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P05AtanArgument = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hInt10 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807570436285080045037 : Int) * 517346214475000000000 = (3807570436285080045037 : Int) * 517346214475000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P05U / q11EdgeS002G037082Y) = q11EdgeS002G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P05LogK : Int := 1
def q11EdgeS002G037082P05LogDown : Rat := ((638904859185 : Rat) / 549755813888)
def q11EdgeS002G037082P05LogUp : Rat := ((1277809718371 : Rat) / 1099511627776)
def q11EdgeS002G037082P05LogY : Rat := ((89149045297 : Rat) / 1188660673073)
theorem q11EdgeS002G037082P05LogK_exact : logRed q11EdgeS002G037082P05LogArgument = q11EdgeS002G037082P05LogK := by
  have hBridge1 : q11EdgeS002G037082P05LogArgument = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := rfl
  have hInt2 : (6352492292017187726801343449350935006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (397633941570770064328405269877111231178729 : Int) * 14765239732903767498359755084342297948331369 + (-924229452526816835838912831732419565615609 : Int) * 6352492292017187726801343449350935006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P05LogArgument.num = (14765239732903767498359755084342297948331369 : Int) ∧ q11EdgeS002G037082P05LogArgument.den = (6352492292017187726801343449350935006250000 : Nat) := N3.canonical hInt2 (397633941570770064328405269877111231178729) (-924229452526816835838912831732419565615609) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14765239732903767498359755084342297948331369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14765239732903767498359755084342297948331369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14765239732903767498359755084342297948331369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6352492292017187726801343449350935006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6352492292017187726801343449350935006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6352492292017187726801343449350935006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12704984584034375453602686898701870012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14765239732903767498359755084342297948331369 : Int) * 1 * (12704984584034375453602686898701870012500000 : Int) = (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P05LogArgument / pow2z (1 : Int)) = N3.frac (14765239732903767498359755084342297948331369) (12704984584034375453602686898701870012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12704984584034375453602686898701870012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12704984584034375453602686898701870012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14765239732903767498359755084342297948331369 : Int) * 3 ≤ (4 : Int) * 12704984584034375453602686898701870012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6524219137426199319331482341780586205005893 rfl
  have hBridge42 : (q11EdgeS002G037082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12704984584034375453602686898701870012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12704984584034375453602686898701870012499999 rfl
  have hInt45 : (2 : Int) * 12704984584034375453602686898701870012500000 ≤ (14765239732903767498359755084342297948331369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18885750030642551587873891455623153819994107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G037082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14765239732903767498359755084342297948331369 : Int) - (Nat.log2 6352492292017187726801343449350935006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G037082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G037082P05LogDown_exact : rdn (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK) = q11EdgeS002G037082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogArgument = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := rfl
  have hInt10 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12704984584034375453602686898701870012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14765239732903767498359755084342297948331369 : Int) * 1 * (12704984584034375453602686898701870012500000 : Int) = (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK) = N3.frac (14765239732903767498359755084342297948331369) (12704984584034375453602686898701870012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12704984584034375453602686898701870012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277809718370 : Int) * 12704984584034375453602686898701870012500000 ≤ (14765239732903767498359755084342297948331369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7735972517687374928366948273235292607505344 rfl
  have hInt18 : (14765239732903767498359755084342297948331369 : Int) * 1099511627776 < ((1277809718370 : Int)+1) * 12704984584034375453602686898701870012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969012066347000525235738625466577404994655 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK)) = N3.frac (1277809718370) 1099511627776 := root129_rdn_cert (1277809718370 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P05LogDown = N3.frac (638904859185) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277809718370 : Int) * 549755813888 = (638904859185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK)) = q11EdgeS002G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P05LogUp_exact : rup (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK) = q11EdgeS002G037082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogArgument = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := rfl
  have hInt10 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12704984584034375453602686898701870012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14765239732903767498359755084342297948331369 : Int) * 1 * (12704984584034375453602686898701870012500000 : Int) = (14765239732903767498359755084342297948331369 : Int) * 6352492292017187726801343449350935006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK) = N3.frac (14765239732903767498359755084342297948331369) (12704984584034375453602686898701870012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12704984584034375453602686898701870012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277809718371 : Int)-1) * 12704984584034375453602686898701870012500000 < (14765239732903767498359755084342297948331369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7735972517687374928366948273235292607505343 rfl
  have hInt18 : (14765239732903767498359755084342297948331369 : Int) * 1099511627776 ≤ (1277809718371 : Int) * 12704984584034375453602686898701870012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4969012066347000525235738625466577404994656 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK)) = N3.frac (1277809718371) 1099511627776 := root129_rup_cert (1277809718371 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P05LogUp = N3.frac (1277809718371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277809718371 : Int) * 1099511627776 = (1277809718371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P05LogArgument / pow2z q11EdgeS002G037082P05LogK)) = q11EdgeS002G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P05LogY_exact : logCoordinate q11EdgeS002G037082P05LogDown = q11EdgeS002G037082P05LogY := by
  have hBridge1 : q11EdgeS002G037082P05LogDown = N3.frac (638904859185) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638904859185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (89149045297 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P05LogDown - (1 : Rat)) = N3.frac (89149045297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638904859185 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188660673073 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P05LogDown + (1 : Rat)) = N3.frac (1188660673073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89149045297 : Int) * 549755813888 * (1188660673073 : Int) = (89149045297 : Int) * 549755813888 * (1188660673073 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P05LogDown - (1 : Rat)) / (q11EdgeS002G037082P05LogDown + (1 : Rat))) = N3.frac (89149045297) (1188660673073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P05LogDown = ((q11EdgeS002G037082P05LogDown - (1 : Rat)) / (q11EdgeS002G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P05LogDown = N3.frac (89149045297) (1188660673073) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt23 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89149045297 : Int) * 1188660673073 = (89149045297 : Int) * 1188660673073 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P05LogDown = q11EdgeS002G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P05LogH0 : Rat := ((19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972 : Rat) / 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785)
def q11EdgeS002G037082P05LogH1 : Rat := ((4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843 : Rat) / 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665)
def q11EdgeS002G037082P05LogH2 : Rat := ((1962590335868487235631571185859790998972181523409537417179360208098714350432 : Rat) / 9773510966791727701287278054148987352626242068006932983797745348019699401385)
def q11EdgeS002G037082P05LogH3 : Rat := ((198504954351944243505878757817949204897767972173359 : Rat) / 1383454281436813345553326148442675966665847796433013)
def q11EdgeS002G037082P05LogH4 : Rat := ((15613584123310230280260500 : Rat) / 139878505375325381339069571)
def q11EdgeS002G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P05LogP1 : Rat := ((7947552277366557818209 : Rat) / 1412914195710357387263329)
def q11EdgeS002G037082P05LogP2 : Rat := ((63163587201474359574652544657876142291967681 : Rat) / 1996326524439846097479547111749893169791988162241)
def q11EdgeS002G037082P05LogP3 : Rat := ((501995911309718710909472940133287906685544759008256942812901303329 : Rat) / 2820638085654178268769777216204613954581888042714843573967603275041760289)
def q11EdgeS002G037082P05LogP4 : Rat := ((3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761 : Rat) / 3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081)
def q11EdgeS002G037082P05LogP5 : Rat := ((31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049 : Rat) / 5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649)
def q11EdgeS002G037082P05LogP6 : Rat := ((251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241 : Rat) / 7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521)
theorem q11EdgeS002G037082P05LogH6_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 6 0 = q11EdgeS002G037082P05LogH6 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P05LogH5_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 5 1 = q11EdgeS002G037082P05LogH5 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1412914195710357387263329 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH6)) = q11EdgeS002G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 5 0 q11EdgeS002G037082P05LogH6 q11EdgeS002G037082P05LogH5 q11EdgeS002G037082P05LogH6_exact hBridge32
theorem q11EdgeS002G037082P05LogH4_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 4 2 = q11EdgeS002G037082P05LogH4 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH4 = N3.frac (15613584123310230280260500) (139878505375325381339069571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15542056152813931259896619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (1 : Int) * (15542056152813931259896619 : Int) = (7947552277366557818209 : Int) * 1412914195710357387263329 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH5) = N3.frac (7947552277366557818209) (15542056152813931259896619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15542056152813931259896619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139878505375325381339069571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15542056152813931259896619 + (7947552277366557818209 : Int) * 9) * (139878505375325381339069571 : Int) = (15613584123310230280260500 : Int) * 9 * 15542056152813931259896619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH5)) = N3.frac (15613584123310230280260500) (139878505375325381339069571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139878505375325381339069571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139878505375325381339069571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15613584123310230280260500 : Int) * 139878505375325381339069571 = (15613584123310230280260500 : Int) * 139878505375325381339069571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH5)) = q11EdgeS002G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 4 1 q11EdgeS002G037082P05LogH5 q11EdgeS002G037082P05LogH4 q11EdgeS002G037082P05LogH5_exact hBridge32
theorem q11EdgeS002G037082P05LogH3_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 3 3 = q11EdgeS002G037082P05LogH3 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH3 = N3.frac (198504954351944243505878757817949204897767972173359) (1383454281436813345553326148442675966665847796433013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH4 = N3.frac (15613584123310230280260500) (139878505375325381339069571) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139878505375325381339069571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197636325919544763650475164063239423809406828061859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (15613584123310230280260500 : Int) * (197636325919544763650475164063239423809406828061859 : Int) = (124089776057068550771941964958540155480163444500 : Int) * 1412914195710357387263329 * 139878505375325381339069571 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH4) = N3.frac (124089776057068550771941964958540155480163444500) (197636325919544763650475164063239423809406828061859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197636325919544763650475164063239423809406828061859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1383454281436813345553326148442675966665847796433013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197636325919544763650475164063239423809406828061859 + (124089776057068550771941964958540155480163444500 : Int) * 7) * (1383454281436813345553326148442675966665847796433013 : Int) = (198504954351944243505878757817949204897767972173359 : Int) * 7 * 197636325919544763650475164063239423809406828061859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH4)) = N3.frac (198504954351944243505878757817949204897767972173359) (1383454281436813345553326148442675966665847796433013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1383454281436813345553326148442675966665847796433013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383454281436813345553326148442675966665847796433013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198504954351944243505878757817949204897767972173359 : Int) * 1383454281436813345553326148442675966665847796433013 = (198504954351944243505878757817949204897767972173359 : Int) * 1383454281436813345553326148442675966665847796433013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH4)) = q11EdgeS002G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 3 2 q11EdgeS002G037082P05LogH4 q11EdgeS002G037082P05LogH3 q11EdgeS002G037082P05LogH4_exact hBridge32
theorem q11EdgeS002G037082P05LogH2_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 2 4 = q11EdgeS002G037082P05LogH2 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH2 = N3.frac (1962590335868487235631571185859790998972181523409537417179360208098714350432) (9773510966791727701287278054148987352626242068006932983797745348019699401385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH3 = N3.frac (198504954351944243505878757817949204897767972173359) (1383454281436813345553326148442675966665847796433013) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1383454281436813345553326148442675966665847796433013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1954702193358345540257455610829797470525248413601386596759549069603939880277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (198504954351944243505878757817949204897767972173359 : Int) * (1954702193358345540257455610829797470525248413601386596759549069603939880277 : Int) = (1577628502028339074823115005998705689386621961630164083962227698954894031 : Int) * 1412914195710357387263329 * 1383454281436813345553326148442675966665847796433013 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH3) = N3.frac (1577628502028339074823115005998705689386621961630164083962227698954894031) (1954702193358345540257455610829797470525248413601386596759549069603939880277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954702193358345540257455610829797470525248413601386596759549069603939880277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9773510966791727701287278054148987352626242068006932983797745348019699401385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1954702193358345540257455610829797470525248413601386596759549069603939880277 + (1577628502028339074823115005998705689386621961630164083962227698954894031 : Int) * 5) * (9773510966791727701287278054148987352626242068006932983797745348019699401385 : Int) = (1962590335868487235631571185859790998972181523409537417179360208098714350432 : Int) * 5 * 1954702193358345540257455610829797470525248413601386596759549069603939880277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH3)) = N3.frac (1962590335868487235631571185859790998972181523409537417179360208098714350432) (9773510966791727701287278054148987352626242068006932983797745348019699401385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9773510966791727701287278054148987352626242068006932983797745348019699401385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9773510966791727701287278054148987352626242068006932983797745348019699401385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1962590335868487235631571185859790998972181523409537417179360208098714350432 : Int) * 9773510966791727701287278054148987352626242068006932983797745348019699401385 = (1962590335868487235631571185859790998972181523409537417179360208098714350432 : Int) * 9773510966791727701287278054148987352626242068006932983797745348019699401385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH3)) = q11EdgeS002G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 2 3 q11EdgeS002G037082P05LogH3 q11EdgeS002G037082P05LogH2 q11EdgeS002G037082P05LogH3_exact hBridge32
theorem q11EdgeS002G037082P05LogH1_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 1 5 = q11EdgeS002G037082P05LogH1 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH1 = N3.frac (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843) (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH2 = N3.frac (1962590335868487235631571185859790998972181523409537417179360208098714350432) (9773510966791727701287278054148987352626242068006932983797745348019699401385) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9773510966791727701287278054148987352626242068006932983797745348019699401385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (1962590335868487235631571185859790998972181523409537417179360208098714350432 : Int) * (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) = (15597789293369193333643150307518046574672901746394777324126625033701346389255594478056272576616288 : Int) * 1412914195710357387263329 * 9773510966791727701287278054148987352626242068006932983797745348019699401385 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH2) = N3.frac (15597789293369193333643150307518046574672901746394777324126625033701346389255594478056272576616288) (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 + (15597789293369193333643150307518046574672901746394777324126625033701346389255594478056272576616288 : Int) * 3) * (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) = (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843 : Int) * 3 * 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH2)) = N3.frac (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843) (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843 : Int) * 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 = (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843 : Int) * 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH2)) = q11EdgeS002G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 1 4 q11EdgeS002G037082P05LogH2 q11EdgeS002G037082P05LogH1 q11EdgeS002G037082P05LogH2_exact hBridge32
theorem q11EdgeS002G037082P05LogH0_exact : hsum (q11EdgeS002G037082P05LogY ^ 2) 0 6 = q11EdgeS002G037082P05LogH0 := by
  have hBridge1 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt2 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge6 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge8 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P05LogH0 = N3.frac (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972) (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P05LogH1 = N3.frac (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843) (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665) := rfl
  have hInt19 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7947552277366557818209 : Int) * (4618641918263666324161369573005961084621701153286986298944172065364743280206263906517053674130719843 : Int) * (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) = (36706898095837048485604272902763822324980973721349603991524454160543209844699727372486327100236974814924036441312703021187 : Int) * 1412914195710357387263329 * 13809132386910891392483179268095329114141084754621774564860136320993125801451024936116992204662310665 := rfl
  have hBridge23 : ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH1) = N3.frac (36706898095837048485604272902763822324980973721349603991524454160543209844699727372486327100236974814924036441312703021187) (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 + (36706898095837048485604272902763822324980973721349603991524454160543209844699727372486327100236974814924036441312703021187 : Int) * 1) * (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) = (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972 : Int) * 1 * 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH1)) = N3.frac (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972) (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972 : Int) * 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 = (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972 : Int) * 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P05LogY ^ 2) * q11EdgeS002G037082P05LogH1)) = q11EdgeS002G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 0 5 q11EdgeS002G037082P05LogH1 q11EdgeS002G037082P05LogH0 q11EdgeS002G037082P05LogH1_exact hBridge32
theorem q11EdgeS002G037082P05LogP0_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P05LogP0 := by
  have hBridge1 : q11EdgeS002G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P05LogP1_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P05LogP1 := by
  have hBridge1 : q11EdgeS002G037082P05LogP1 = N3.frac (7947552277366557818209) (1412914195710357387263329) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7947552277366557818209 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP0 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7947552277366557818209 : Int) * 1412914195710357387263329 = (7947552277366557818209 : Int) * 1412914195710357387263329 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP0 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 0 q11EdgeS002G037082P05LogP0 q11EdgeS002G037082P05LogP1 q11EdgeS002G037082P05LogP0_exact hBridge19
theorem q11EdgeS002G037082P05LogP2_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P05LogP2 := by
  have hBridge1 : q11EdgeS002G037082P05LogP2 = N3.frac (63163587201474359574652544657876142291967681) (1996326524439846097479547111749893169791988162241) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP1 = N3.frac (7947552277366557818209) (1412914195710357387263329) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1996326524439846097479547111749893169791988162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7947552277366557818209 : Int) * (7947552277366557818209 : Int) * (1996326524439846097479547111749893169791988162241 : Int) = (63163587201474359574652544657876142291967681 : Int) * 1412914195710357387263329 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP1 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (63163587201474359574652544657876142291967681) (1996326524439846097479547111749893169791988162241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1996326524439846097479547111749893169791988162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996326524439846097479547111749893169791988162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63163587201474359574652544657876142291967681 : Int) * 1996326524439846097479547111749893169791988162241 = (63163587201474359574652544657876142291967681 : Int) * 1996326524439846097479547111749893169791988162241 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP1 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 1 q11EdgeS002G037082P05LogP1 q11EdgeS002G037082P05LogP2 q11EdgeS002G037082P05LogP1_exact hBridge19
theorem q11EdgeS002G037082P05LogP3_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P05LogP3 := by
  have hBridge1 : q11EdgeS002G037082P05LogP3 = N3.frac (501995911309718710909472940133287906685544759008256942812901303329) (2820638085654178268769777216204613954581888042714843573967603275041760289) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP2 = N3.frac (63163587201474359574652544657876142291967681) (1996326524439846097479547111749893169791988162241) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (1996326524439846097479547111749893169791988162241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2820638085654178268769777216204613954581888042714843573967603275041760289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63163587201474359574652544657876142291967681 : Int) * (7947552277366557818209 : Int) * (2820638085654178268769777216204613954581888042714843573967603275041760289 : Int) = (501995911309718710909472940133287906685544759008256942812901303329 : Int) * 1996326524439846097479547111749893169791988162241 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP2 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (501995911309718710909472940133287906685544759008256942812901303329) (2820638085654178268769777216204613954581888042714843573967603275041760289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2820638085654178268769777216204613954581888042714843573967603275041760289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2820638085654178268769777216204613954581888042714843573967603275041760289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501995911309718710909472940133287906685544759008256942812901303329 : Int) * 2820638085654178268769777216204613954581888042714843573967603275041760289 = (501995911309718710909472940133287906685544759008256942812901303329 : Int) * 2820638085654178268769777216204613954581888042714843573967603275041760289 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP2 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 2 q11EdgeS002G037082P05LogP2 q11EdgeS002G037082P05LogP3 q11EdgeS002G037082P05LogP2_exact hBridge19
theorem q11EdgeS002G037082P05LogP4_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P05LogP4 := by
  have hBridge1 : q11EdgeS002G037082P05LogP4 = N3.frac (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761) (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP3 = N3.frac (501995911309718710909472940133287906685544759008256942812901303329) (2820638085654178268769777216204613954581888042714843573967603275041760289) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (2820638085654178268769777216204613954581888042714843573967603275041760289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501995911309718710909472940133287906685544759008256942812901303329 : Int) * (7947552277366557818209 : Int) * (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 : Int) = (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761 : Int) * 2820638085654178268769777216204613954581888042714843573967603275041760289 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP3 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761) (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761 : Int) * 3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 = (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761 : Int) * 3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP3 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 3 q11EdgeS002G037082P05LogP3 q11EdgeS002G037082P05LogP4 q11EdgeS002G037082P05LogP3_exact hBridge19
theorem q11EdgeS002G037082P05LogP5_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P05LogP5 := by
  have hBridge1 : q11EdgeS002G037082P05LogP5 = N3.frac (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049) (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP4 = N3.frac (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761) (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3989638748158255519117615564554677393320647261169786799154413901822235215178530748517761 : Int) * (7947552277366557818209 : Int) * (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 : Int) = (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049 : Int) * 3985319592182075437946083482855794838135955196139040278458913801152417258716024512587876538142081 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP4 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049) (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049 : Int) * 5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 = (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049 : Int) * 5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP4 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 4 q11EdgeS002G037082P05LogP4 q11EdgeS002G037082P05LogP5 q11EdgeS002G037082P05LogP4_exact hBridge19
theorem q11EdgeS002G037082P05LogP6_exact : (q11EdgeS002G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P05LogP6 := by
  have hBridge1 : q11EdgeS002G037082P05LogP6 = N3.frac (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241) (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521) := rfl
  have hBridge2 : q11EdgeS002G037082P05LogP5 = N3.frac (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049) (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649) := rfl
  have hBridge3 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hInt4 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge8 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge10 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge9.trans hBridge8
  have hInt11 : (5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31707862518795006482277998771026452658487517071605224568830292334235491579565814281736295682086687132845710049 : Int) * (7947552277366557818209 : Int) * (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 : Int) = (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241 : Int) * 5630914626236666623746677956807965917574224372992137885921256120667581435534034532782249977758709776128262434814763047649 * 1412914195710357387263329 := rfl
  have hBridge15 : (q11EdgeS002G037082P05LogP5 * (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241) (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241 : Int) * 7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 = (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241 : Int) * 7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 := rfl
  have hBridge19 : (q11EdgeS002G037082P05LogP5 * (q11EdgeS002G037082P05LogY ^ 2)) = q11EdgeS002G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05LogY ^ 2) 5 q11EdgeS002G037082P05LogP5 q11EdgeS002G037082P05LogP6 q11EdgeS002G037082P05LogP5_exact hBridge19
def q11EdgeS002G037082P05LogPositive : QI := ⟨((927359474609 : Rat) / 1099511627776), ((927359474611 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P05LogPositive_exact : logPos q11EdgeS002G037082P05LogArgument q11EdgeS002G037082P05LogK = q11EdgeS002G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P05LogArgument q11EdgeS002G037082P05LogK q11EdgeS002G037082P05LogDown q11EdgeS002G037082P05LogUp q11EdgeS002G037082P05LogY q11EdgeS002G037082P05LogH0 q11EdgeS002G037082P05LogP6 q11EdgeS002G037082P05LogPositive
    q11EdgeS002G037082P05LogDown_exact q11EdgeS002G037082P05LogUp_exact q11EdgeS002G037082P05LogY_exact q11EdgeS002G037082P05LogH0_exact q11EdgeS002G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05LogDown = N3.frac (638904859185) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082P05LogUp = N3.frac (1277809718371) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P05LogY = N3.frac (89149045297) (1188660673073) := rfl
  have hBridge7 : q11EdgeS002G037082P05LogH0 = N3.frac (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972) (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785) := rfl
  have hBridge8 : q11EdgeS002G037082P05LogP6 = N3.frac (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241) (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638904859185 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638904859184 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188660673073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188660673072 rfl
  have hInt15 : (0 : Int) * 1188660673073 ≤ (89149045297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89149045297 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G037082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89149045297 : Int) * (19547826078005886899767843393242365726719668426139107378708676912273712883970129383462982500034166349099353373074466663124972 : Int) * (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) = (1742670032486024666660062369448165845870772043742695982527646771419227325155425569601292109618264199903491369009625368705044568399856684 : Int) * 1188660673073 * 19511119179910049851282239120339601904394687452417757774717152458113169674125429656090496172933929374284429336633153960103785 := rfl
  have hBridge21 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0) = N3.frac (1742670032486024666660062369448165845870772043742695982527646771419227325155425569601292109618264199903491369009625368705044568399856684) (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1742670032486024666660062369448165845870772043742695982527646771419227325155425569601292109618264199903491369009625368705044568399856684 : Int) * (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) = (3485340064972049333320124738896331691741544087485391965055293542838454650310851139202584219236528399806982738019250737410089136799713368 : Int) * 1 * 23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) = N3.frac (3485340064972049333320124738896331691741544087485391965055293542838454650310851139202584219236528399806982738019250737410089136799713368) (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9456983376215543323067429570579486053789518596313988063559919340162740293809634108521602582835363306434060847676361237947054762315363541423073093754337170033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89149045297 : Int) * (251999894971674973969418694111542320706905409528432486610732785010844840862617633555590652272349067415545927909432448789986866482241 : Int) * (9456983376215543323067429570579486053789518596313988063559919340162740293809634108521602582835363306434060847676361237947054762315363541423073093754337170033 : Int) = (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 1188660673073 * 7955999210242867503970748633314649422710016072396934503674744795224232949581453094143173109726422041241396432290091672268085603804436871737363521 := rfl
  have hBridge31 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) = N3.frac (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577) (9456983376215543323067429570579486053789518596313988063559919340162740293809634108521602582835363306434060847676361237947054762315363541423073093754337170033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188660673073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89149045297 : Int) * (89149045297 : Int) * (1412914195710357387263329 : Int) = (7947552277366557818209 : Int) * 1188660673073 * 1188660673073 := rfl
  have hBridge36 : (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) = N3.frac (7947552277366557818209) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G037082P05LogY ^ 2) = (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogY) := pow_two q11EdgeS002G037082P05LogY
  have hBridge38 : (q11EdgeS002G037082P05LogY ^ 2) = N3.frac (7947552277366557818209) (1412914195710357387263329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1412914195710357387263329 - (7947552277366557818209 : Int) * 1) * (1412914195710357387263329 : Int) = (1404966643432990829445120 : Int) * 1 * 1412914195710357387263329 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2)) = N3.frac (1404966643432990829445120) (1412914195710357387263329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9456983376215543323067429570579486053789518596313988063559919340162740293809634108521602582835363306434060847676361237947054762315363541423073093754337170033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1412914195710357387263329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9403788447608521925230657174562587227331190656091460638448543821026477320001136971542435336541977118858149205271596813648617616055106851518138299294406410240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1404966643432990829445120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 1412914195710357387263329 * (9403788447608521925230657174562587227331190656091460638448543821026477320001136971542435336541977118858149205271596813648617616055106851518138299294406410240 : Int) = (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 9456983376215543323067429570579486053789518596313988063559919340162740293809634108521602582835363306434060847676361237947054762315363541423073093754337170033 * (1404966643432990829445120 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))) = N3.frac (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577) (9403788447608521925230657174562587227331190656091460638448543821026477320001136971542435336541977118858149205271596813648617616055106851518138299294406410240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9403788447608521925230657174562587227331190656091460638448543821026477320001136971542435336541977118858149205271596813648617616055106851518138299294406410240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * (4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 : Int) = (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 1 * 9403788447608521925230657174562587227331190656091460638448543821026477320001136971542435336541977118858149205271596813648617616055106851518138299294406410240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2)))) = N3.frac (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577) (4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G037082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G037082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277809718371 : Int) * 549755813888 - (638904859185 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277809718370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638904859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1277809718370 : Int) = (1 : Int) * 1099511627776 * (638904859185 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) / q11EdgeS002G037082P05LogDown) = N3.frac (1) (1277809718370) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3485340064972049333320124738896331691741544087485391965055293542838454650310851139202584219236528399806982738019250737410089136799713368 : Int) * 4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 - (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305) * (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) = (32645243548707644266892411362033986083566987843686933139200995966662411916735800884478724153713010723704410808223704261201719796403352807680029201432545648437 : Int) * 23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 * 4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) = N3.frac (32645243548707644266892411362033986083566987843686933139200995966662411916735800884478724153713010723704410808223704261201719796403352807680029201432545648437) (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G037082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32645243548707644266892411362033986083566987843686933139200995966662411916735800884478724153713010723704410808223704261201719796403352807680029201432545648437 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544) * (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Int) = (87364140425481120240986155330204715784462438236323290958571266828774048949888396708181926254576448486663166311893287823185314138720793430431468992507057539163791110323512249 : Int) * 217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogK : Rat) * L2.lo)) = N3.frac (87364140425481120240986155330204715784462438236323290958571266828774048949888396708181926254576448486663166311893287823185314138720793430431468992507057539163791110323512249) (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3485340064972049333320124738896331691741544087485391965055293542838454650310851139202584219236528399806982738019250737410089136799713368 : Int) * 4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 + (22465550051669094786361003054108473519232411414744563158266563057294769354300255967838298227017422991624210649181889890740172000060393955070577 : Int) * 23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305) * (1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720 : Int) = (163226217743548600418585927931961229201245937333200551070078591821491178735811474605835307486822194912302936090540651691328521015146285997864173909169970848759 : Int) * 23192100056799399635822129904873402644014661783836359617672769143058756704451385287633844094718175095195575513026071681903800467034881305 * 4701894223804260962615328587281293613665595328045730319224271910513238660000568485771217668270988559429074602635798406824308808027553425759069149647203205120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) = N3.frac (163226217743548600418585927931961229201245937333200551070078591821491178735811474605835307486822194912302936090540651691328521015146285997864173909169970848759) (1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277809718370 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((163226217743548600418585927931961229201245937333200551070078591821491178735811474605835307486822194912302936090540651691328521015146285997864173909169970848759 : Int) * 1277809718370 + (1 : Int) * 1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720) * (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) = (32645243548879719974950488052727461384593925353148966367626091801693179076611588242471875470582201821687599123594068144861707018805903237800502990979537510603 : Int) * 1086137565698784282364140903661978824756752520778563703740806811328558130460131320213151281370598357228116233208869431976415334654364841350344973568503940382720 * 1277809718370 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) / q11EdgeS002G037082P05LogDown)) = N3.frac (32645243548879719974950488052727461384593925353148966367626091801693179076611588242471875470582201821687599123594068144861707018805903237800502990979537510603) (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G037082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32645243548879719974950488052727461384593925353148966367626091801693179076611588242471875470582201821687599123594068144861707018805903237800502990979537510603 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544) * (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Int) = (87364140425563172332715941346589428078802460175693650853026435714570824720373296572502139068412173013080812038881357145344895546765763140073763330961239606289144444137036871 : Int) * 217227513139756856472828180732395764951350504155712740748161362265711626092026264042630256274119671445623246641773886395283066930872968270068994713700788076544 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) / q11EdgeS002G037082P05LogDown)) + ((q11EdgeS002G037082P05LogK : Rat) * L2.hi)) = N3.frac (87364140425563172332715941346589428078802460175693650853026435714570824720373296572502139068412173013080812038881357145344895546765763140073763330961239606289144444137036871) (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927359474609 : Int) * 103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 ≤ (87364140425481120240986155330204715784462438236323290958571266828774048949888396708181926254576448486663166311893287823185314138720793430431468992507057539163791110323512249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73696418344011808061752762361008995289740827955222962618423302558256439266350922093010024799832164311727363506635737705043203595515558633255233441718785591043350863464628224 rfl
  have hInt114 : (87364140425481120240986155330204715784462438236323290958571266828774048949888396708181926254576448486663166311893287823185314138720793430431468992507057539163791110323512249 : Int) * 1099511627776 < ((927359474609 : Int)+1) * 103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29885731705081846796277643032780184012165044463997361300949905614404210077152202164378212330389999577977935223152988336408759319367562986002214141337086408956649136535371775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogK : Rat) * L2.lo))) = N3.frac (927359474609) 1099511627776 := root129_rdn_cert (927359474609 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927359474611 : Int)-1) * 103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 < (87364140425563172332715941346589428078802460175693650853026435714570824720373296572502139068412173013080812038881357145344895546765763140073763330961239606289144444137036871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60331497235160843623039978358456970168491743615352936978451268523924616569926532474872515971402367712365058916057313257901947938045567783064582078328654691500109642539728895 rfl
  have hInt118 : (87364140425563172332715941346589428078802460175693650853026435714570824720373296572502139068412173013080812038881357145344895546765763140073763330961239606289144444137036871 : Int) * 1099511627776 ≤ (927359474611 : Int) * 103582150049093654858030405393789179301905872419220323919373208172660649343503124257388237130222163889705298729788726041451962914883121619257447583055872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43250652813932811234990427035332209133414128803867386940921939648736032773576591782515721158819796177340239813731412783550014976837553836192865504727217308499890357460271104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) / q11EdgeS002G037082P05LogDown)) + ((q11EdgeS002G037082P05LogK : Rat) * L2.hi))) = N3.frac (927359474611) 1099511627776 := root129_rup_cert (927359474611 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G037082P05LogPositive.lo = N3.frac (927359474609) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G037082P05LogPositive.hi = N3.frac (927359474611) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927359474609 : Int) * 1099511627776 = (927359474609 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogK : Rat) * L2.lo))) = q11EdgeS002G037082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927359474611 : Int) * 1099511627776 = (927359474611 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G037082P05LogY * q11EdgeS002G037082P05LogP6) / ((1 : Rat) - (q11EdgeS002G037082P05LogY ^ 2))))) + ((q11EdgeS002G037082P05LogUp - q11EdgeS002G037082P05LogDown) / q11EdgeS002G037082P05LogDown)) + ((q11EdgeS002G037082P05LogK : Rat) * L2.hi))) = q11EdgeS002G037082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G037082P05LogValue : QI := ⟨((927359474609 : Rat) / 1099511627776), ((927359474611 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082P05LogValue_exact : logI q11EdgeS002G037082P05LogArgument = q11EdgeS002G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P05LogArgument q11EdgeS002G037082P05LogK q11EdgeS002G037082P05LogPositive q11EdgeS002G037082P05LogValue q11EdgeS002G037082P05LogK_exact q11EdgeS002G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05LogArgument = N3.frac (14765239732903767498359755084342297948331369) (6352492292017187726801343449350935006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6352492292017187726801343449350935006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6352492292017187726801343449350935006249999 rfl
  have hInt7 : (0 : Int) * 6352492292017187726801343449350935006250000 < (14765239732903767498359755084342297948331369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14765239732903767498359755084342297948331368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P05LogPositive.lo = N3.frac (927359474609) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082P05LogPositive.hi = N3.frac (927359474611) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082P05LogValue.lo = N3.frac (927359474609) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082P05LogValue.hi = N3.frac (927359474611) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927359474609 : Int) * 1099511627776 = (927359474609 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082P05LogPositive.lo = q11EdgeS002G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927359474611 : Int) * 1099511627776 = (927359474611 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082P05LogPositive.hi = q11EdgeS002G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P05AtanMagnitude : Rat := ((3807570436285080045037 : Rat) / 517346214475000000000)
def q11EdgeS002G037082P05AtanReduced : Rat := ((517346214475000000000 : Rat) / 3807570436285080045037)
def q11EdgeS002G037082P05AtanRatio : Rat := ((-1738185578385080045037 : Rat) / 15747627959615320180148)
def q11EdgeS002G037082P05AtanDown : Rat := ((-121361468507 : Rat) / 1099511627776)
def q11EdgeS002G037082P05AtanUp : Rat := ((-60680734253 : Rat) / 549755813888)
def q11EdgeS002G037082P05AtanIndex : Nat := 1
theorem q11EdgeS002G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P05AtanArgument = q11EdgeS002G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P05AtanArgument = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt5 : (0 : Int) * 517346214475000000000 ≤ (3807570436285080045037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807570436285080045037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P05AtanMagnitude = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hInt8 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3807570436285080045037 : Int) * 517346214475000000000 = (3807570436285080045037 : Int) * 517346214475000000000 := rfl
  have hBridge11 : q11EdgeS002G037082P05AtanArgument = q11EdgeS002G037082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P05AtanMagnitude = q11EdgeS002G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P05AtanMagnitude = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt5 : (1 : Int) * 517346214475000000000 < (3807570436285080045037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3290224221810080045036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (517346214475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 517346214475000000000 * (3807570436285080045037 : Int) = (517346214475000000000 : Int) * 1 * (3807570436285080045037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P05AtanMagnitude) = N3.frac (517346214475000000000) (3807570436285080045037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P05AtanReduced = N3.frac (517346214475000000000) (3807570436285080045037) := rfl
  have hInt14 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (517346214475000000000 : Int) * 3807570436285080045037 = (517346214475000000000 : Int) * 3807570436285080045037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P05AtanMagnitude) = q11EdgeS002G037082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P05AtanIndex_exact : atIdx q11EdgeS002G037082P05AtanReduced = q11EdgeS002G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P05AtanReduced = N3.frac (517346214475000000000) (3807570436285080045037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3807570436285080045037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3807570436285080045036 rfl
  have hInt12 : (1 : Int) * 3807570436285080045037 ≤ (517346214475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331199279514919954963 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3807570436285080045037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3807570436285080045036 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (517346214475000000000 : Int) * 8 < (3 : Int) * 3807570436285080045037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7283941593055240135110 rfl
  have hBridge25 : q11EdgeS002G037082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G037082P05AtanIndex]
theorem q11EdgeS002G037082P05AtanRatio_exact : (q11EdgeS002G037082P05AtanReduced - (q11EdgeS002G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P05AtanReduced * ((q11EdgeS002G037082P05AtanIndex : Rat) / 4)) = q11EdgeS002G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P05AtanReduced = N3.frac (517346214475000000000) (3807570436285080045037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G037082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G037082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15230281745140320180148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((517346214475000000000 : Int) * 4 - (1 : Int) * 3807570436285080045037) * (15230281745140320180148 : Int) = (-1738185578385080045037 : Int) * 3807570436285080045037 * 4 := rfl
  have hBridge16 : (q11EdgeS002G037082P05AtanReduced - ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1738185578385080045037) (15230281745140320180148) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (517346214475000000000 : Int) * (1 : Int) * (3807570436285080045037 : Int) = (129336553618750000000 : Int) * 3807570436285080045037 * 4 := rfl
  have hBridge22 : (q11EdgeS002G037082P05AtanReduced * ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (129336553618750000000) (3807570436285080045037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3807570436285080045037 + (129336553618750000000 : Int) * 1) * (3807570436285080045037 : Int) = (3936906989903830045037 : Int) * 1 * 3807570436285080045037 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P05AtanReduced * ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3936906989903830045037) (3807570436285080045037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15230281745140320180148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3807570436285080045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15747627959615320180148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3936906989903830045037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1738185578385080045037 : Int) * 3807570436285080045037 * (15747627959615320180148 : Int) = (-1738185578385080045037 : Int) * 15230281745140320180148 * (3936906989903830045037 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P05AtanReduced - ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P05AtanReduced * ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1738185578385080045037) (15747627959615320180148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P05AtanRatio = N3.frac (-1738185578385080045037) (15747627959615320180148) := rfl
  have hInt35 : (15747627959615320180148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15747627959615320180148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1738185578385080045037 : Int) * 15747627959615320180148 = (-1738185578385080045037 : Int) * 15747627959615320180148 := rfl
  have hBridge38 : ((q11EdgeS002G037082P05AtanReduced - ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P05AtanReduced * ((q11EdgeS002G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P05AtanDown_exact : rdn q11EdgeS002G037082P05AtanRatio = q11EdgeS002G037082P05AtanDown := by
  have hBridge1 : q11EdgeS002G037082P05AtanRatio = N3.frac (-1738185578385080045037) (15747627959615320180148) := rfl
  have hInt2 : 0 < (15747627959615320180148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121361468507 : Int) * 15747627959615320180148 ≤ (-1738185578385080045037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13859946207065808451324 rfl
  have hInt4 : (-1738185578385080045037 : Int) * 1099511627776 < ((-121361468507 : Int)+1) * 15747627959615320180148 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1887681752549511728823 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P05AtanRatio) = N3.frac (-121361468507) 1099511627776 := root129_rdn_cert (-121361468507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121361468507 : Int) * 1099511627776 = (-121361468507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P05AtanRatio) = q11EdgeS002G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P05AtanUp_exact : rup q11EdgeS002G037082P05AtanRatio = q11EdgeS002G037082P05AtanUp := by
  have hBridge1 : q11EdgeS002G037082P05AtanRatio = N3.frac (-1738185578385080045037) (15747627959615320180148) := rfl
  have hInt2 : 0 < (15747627959615320180148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121361468506 : Int)-1) * 15747627959615320180148 < (-1738185578385080045037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13859946207065808451323 rfl
  have hInt4 : (-1738185578385080045037 : Int) * 1099511627776 ≤ (-121361468506 : Int) * 15747627959615320180148 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1887681752549511728824 rfl
  have hBridge5 : (rup q11EdgeS002G037082P05AtanRatio) = N3.frac (-121361468506) 1099511627776 := root129_rup_cert (-121361468506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P05AtanUp = N3.frac (-60680734253) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121361468506 : Int) * 549755813888 = (-60680734253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P05AtanRatio) = q11EdgeS002G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P05AtanH0 : Rat := ((8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G037082P05AtanH1 : Rat := ((2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G037082P05AtanH2 : Rat := ((1213869665904317314793255547510502554900506833863075120512065456827159799213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G037082P05AtanH3 : Rat := ((143331282807677397683168290476432990167847975701839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082P05AtanH4 : Rat := ((13165626561417340946486495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P05AtanP1 : Rat := ((14728606038175552809049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P05AtanP2 : Rat := ((216931835827781353770724743664488994656284401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P05AtanP3 : Rat := ((3195103547045568168443034044020629609929971672214869914836590344649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P05AtanP4 : Rat := ((47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P05AtanP5 : Rat := ((693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P05AtanP6 : Rat := ((10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P05AtanH6_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 6 0 = q11EdgeS002G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P05AtanH5_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 5 1 = q11EdgeS002G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14728606038175552809049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH6)) = q11EdgeS002G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 5 0 q11EdgeS002G037082P05AtanH6 q11EdgeS002G037082P05AtanH5 q11EdgeS002G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c35ca5002b923722 : q11EdgeS002G037082P05AtanH4 = N3.frac (13165626561417340946486495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanH4_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 4 2 = q11EdgeS002G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH4 = N3.frac (13165626561417340946486495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c35ca5002b923722
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14728606038175552809049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14728606038175552809049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH5) = N3.frac (-14728606038175552809049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14728606038175552809049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165626561417340946486495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH5)) = N3.frac (13165626561417340946486495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165626561417340946486495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165626561417340946486495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH5)) = q11EdgeS002G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 4 1 q11EdgeS002G037082P05AtanH5 q11EdgeS002G037082P05AtanH4 q11EdgeS002G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fc2ec68b36bec435 : q11EdgeS002G037082P05AtanH3 = N3.frac (143331282807677397683168290476432990167847975701839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanH3_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 3 3 = q11EdgeS002G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH3 = N3.frac (143331282807677397683168290476432990167847975701839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc2ec68b36bec435
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH4 = N3.frac (13165626561417340946486495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c35ca5002b923722
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14728606038175552809049 : Int) * (13165626561417340946486495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-193911326868855888428072566068432682584192293255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH4) = N3.frac (-193911326868855888428072566068432682584192293255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-193911326868855888428072566068432682584192293255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143331282807677397683168290476432990167847975701839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH4)) = N3.frac (143331282807677397683168290476432990167847975701839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143331282807677397683168290476432990167847975701839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143331282807677397683168290476432990167847975701839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH4)) = q11EdgeS002G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 3 2 q11EdgeS002G037082P05AtanH4 q11EdgeS002G037082P05AtanH3 q11EdgeS002G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b606c5a4940c94b7 : q11EdgeS002G037082P05AtanH2 = N3.frac (1213869665904317314793255547510502554900506833863075120512065456827159799213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanH2_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 2 4 = q11EdgeS002G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH2 = N3.frac (1213869665904317314793255547510502554900506833863075120512065456827159799213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b606c5a4940c94b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH3 = N3.frac (143331282807677397683168290476432990167847975701839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fc2ec68b36bec435
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14728606038175552809049 : Int) * (143331282807677397683168290476432990167847975701839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2111069997420605121593924100867995313587901334345763493241528133725141111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH3) = N3.frac (-2111069997420605121593924100867995313587901334345763493241528133725141111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2111069997420605121593924100867995313587901334345763493241528133725141111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213869665904317314793255547510502554900506833863075120512065456827159799213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH3)) = N3.frac (1213869665904317314793255547510502554900506833863075120512065456827159799213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213869665904317314793255547510502554900506833863075120512065456827159799213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213869665904317314793255547510502554900506833863075120512065456827159799213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH3)) = q11EdgeS002G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 2 3 q11EdgeS002G037082P05AtanH3 q11EdgeS002G037082P05AtanH2 q11EdgeS002G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b45f7df1f0d26ca0 : q11EdgeS002G037082P05AtanH1 = N3.frac (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanH1_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 1 5 = q11EdgeS002G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH1 = N3.frac (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b45f7df1f0d26ca0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH2 = N3.frac (1213869665904317314793255547510502554900506833863075120512065456827159799213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b606c5a4940c94b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14728606038175552809049 : Int) * (1213869665904317314793255547510502554900506833863075120512065456827159799213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17878608090796468962600764422208788612567202644838426400620068932918931431322426785722248969478437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH2) = N3.frac (-17878608090796468962600764422208788612567202644838426400620068932918931431322426785722248969478437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17878608090796468962600764422208788612567202644838426400620068932918931431322426785722248969478437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH2)) = N3.frac (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH2)) = q11EdgeS002G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 1 4 q11EdgeS002G037082P05AtanH2 q11EdgeS002G037082P05AtanH1 q11EdgeS002G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1d69467b708fa241 : q11EdgeS002G037082P05AtanH0 = N3.frac (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanH0_exact : hsum (-q11EdgeS002G037082P05AtanDown ^ 2) 0 6 = q11EdgeS002G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge8 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (-14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P05AtanH0 = N3.frac (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d69467b708fa241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P05AtanH1 = N3.frac (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b45f7df1f0d26ca0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14728606038175552809049 : Int) * (2449186418397854676203649306203623903753556520677095522888212988101744851845317408490798961442266843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36073101870632198225814006891468036857194689552706401028943155986102908646897424747683813853240281373568519818726883062307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH1) = N3.frac (-36073101870632198225814006891468036857194689552706401028943155986102908646897424747683813853240281373568519818726883062307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36073101870632198225814006891468036857194689552706401028943155986102908646897424747683813853240281373568519818726883062307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH1)) = N3.frac (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P05AtanDown ^ 2)) * q11EdgeS002G037082P05AtanH1)) = q11EdgeS002G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P05AtanDown ^ 2) 0 5 q11EdgeS002G037082P05AtanH1 q11EdgeS002G037082P05AtanH0 q11EdgeS002G037082P05AtanH1_exact hBridge33
theorem q11EdgeS002G037082P05AtanP0_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17376e55db84e253 : q11EdgeS002G037082P05AtanP1 = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP1_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP1 = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17376e55db84e253
  have hBridge2 : q11EdgeS002G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP0 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14728606038175552809049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14728606038175552809049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP0 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 0 q11EdgeS002G037082P05AtanP0 q11EdgeS002G037082P05AtanP1 q11EdgeS002G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3e3beee172cc68ba : q11EdgeS002G037082P05AtanP2 = N3.frac (216931835827781353770724743664488994656284401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP2_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP2 = N3.frac (216931835827781353770724743664488994656284401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3beee172cc68ba
  have hBridge2 : q11EdgeS002G037082P05AtanP1 = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17376e55db84e253
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14728606038175552809049 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (216931835827781353770724743664488994656284401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP1 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (216931835827781353770724743664488994656284401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216931835827781353770724743664488994656284401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (216931835827781353770724743664488994656284401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP1 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 1 q11EdgeS002G037082P05AtanP1 q11EdgeS002G037082P05AtanP2 q11EdgeS002G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85035d4fa9264066 : q11EdgeS002G037082P05AtanP3 = N3.frac (3195103547045568168443034044020629609929971672214869914836590344649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP3_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP3 = N3.frac (3195103547045568168443034044020629609929971672214869914836590344649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85035d4fa9264066
  have hBridge2 : q11EdgeS002G037082P05AtanP2 = N3.frac (216931835827781353770724743664488994656284401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e3beee172cc68ba
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216931835827781353770724743664488994656284401 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3195103547045568168443034044020629609929971672214869914836590344649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP2 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (3195103547045568168443034044020629609929971672214869914836590344649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3195103547045568168443034044020629609929971672214869914836590344649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3195103547045568168443034044020629609929971672214869914836590344649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP2 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 2 q11EdgeS002G037082P05AtanP2 q11EdgeS002G037082P05AtanP3 q11EdgeS002G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be896e35b90da919 : q11EdgeS002G037082P05AtanP4 = N3.frac (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP4_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP4 = N3.frac (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be896e35b90da919
  have hBridge2 : q11EdgeS002G037082P05AtanP3 = N3.frac (3195103547045568168443034044020629609929971672214869914836590344649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85035d4fa9264066
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3195103547045568168443034044020629609929971672214869914836590344649 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP3 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP3 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 3 q11EdgeS002G037082P05AtanP3 q11EdgeS002G037082P05AtanP4 q11EdgeS002G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2b36ed0dad2f021 : q11EdgeS002G037082P05AtanP5 = N3.frac (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP5_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP5 = N3.frac (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b36ed0dad2f021
  have hBridge2 : q11EdgeS002G037082P05AtanP4 = N3.frac (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be896e35b90da919
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47059421395611481789756945496578195692540325378681681532281066610587445227474402995928801 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP4 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP4 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 4 q11EdgeS002G037082P05AtanP4 q11EdgeS002G037082P05AtanP5 q11EdgeS002G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f544fe6744a16128 : q11EdgeS002G037082P05AtanP6 = N3.frac (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanP6_exact : (q11EdgeS002G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P05AtanP6 = N3.frac (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f544fe6744a16128
  have hBridge2 : q11EdgeS002G037082P05AtanP5 = N3.frac (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b36ed0dad2f021
  have hBridge3 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121361468507 : Int) * (-121361468507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14728606038175552809049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P05AtanDown ^ 2) = (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanDown) := pow_two q11EdgeS002G037082P05AtanDown
  have hBridge10 : (q11EdgeS002G037082P05AtanDown ^ 2) = N3.frac (14728606038175552809049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (693119678120451071008961401542567663233177320402245137151284043447169208320460282870017788064380000326352520249 : Int) * (14728606038175552809049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P05AtanP5 * (q11EdgeS002G037082P05AtanDown ^ 2)) = N3.frac (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P05AtanP5 * (q11EdgeS002G037082P05AtanDown ^ 2)) = q11EdgeS002G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P05AtanDown ^ 2) 5 q11EdgeS002G037082P05AtanP5 q11EdgeS002G037082P05AtanP6 q11EdgeS002G037082P05AtanP5_exact hBridge19
def q11EdgeS002G037082P05AtanSeries : QI := ⟨((-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283 : Rat) / (45045 * 2 ^ 520)), ((-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082P05AtanShifted : QI := ⟨((1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G037082P05AtanPositive : QI := ⟨((21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G037082P05AtanValue : QI := ⟨((24666001875 : Rat) / 17179869184), ((789312060001 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ae73f68eb042bf45 : q11EdgeS002G037082P05AtanSeries.lo = N3.frac (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59c30d1d2fe920b8 : q11EdgeS002G037082P05AtanSeries.hi = N3.frac (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanSeries_exact : atser q11EdgeS002G037082P05AtanRatio = q11EdgeS002G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P05AtanRatio q11EdgeS002G037082P05AtanDown q11EdgeS002G037082P05AtanUp q11EdgeS002G037082P05AtanH0 q11EdgeS002G037082P05AtanP6 q11EdgeS002G037082P05AtanSeries
    q11EdgeS002G037082P05AtanDown_exact q11EdgeS002G037082P05AtanUp_exact q11EdgeS002G037082P05AtanH0_exact q11EdgeS002G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05AtanDown = N3.frac (-121361468507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P05AtanUp = N3.frac (-60680734253) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G037082P05AtanH0 = N3.frac (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1d69467b708fa241
  have hBridge7 : q11EdgeS002G037082P05AtanP6 = N3.frac (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f544fe6744a16128
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121361468507 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121361468506 rfl
  have hBridge11 : q11EdgeS002G037082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121361468507 : Int) * (8911422725700506064931945924098968107695235882600553070929291514427241101641457314644037335262437304551835971066843181485533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1081503348477666066313200852365763930353252753920163370778367349351983957099755707896757126978784485516429608951658451961764198655609231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) = N3.frac (-1081503348477666066313200852365763930353252753920163370778367349351983957099755707896757126978784485516429608951658451961764198655609231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G037082P05AtanDown) = N3.frac (121361468507) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121361468507) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121361468507 : Int) * (10208686676343171242247339540959388339412539878229904431892673114202238919180852676966406228490900363968457153771805385131932602933201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) = N3.frac (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat)) = N3.frac (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1081503348477666066313200852365763930353252753920163370778367349351983957099755707896757126978784485516429608951658451961764198655609231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) - (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat))) = N3.frac (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1081503348477666066313200852365763930353252753920163370778367349351983957099755707896757126978784485516429608951658451961764198655609231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1238941206568852278640508565604678644519597985312680161616762374553300633019056770393065153795967050657832750408855815512222044630924208986200907 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16996945185661975786978088274511831153634657993166312829469471548742236482130380043026735191648670977521549114478531829020720006954708485188868793875535891895773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) + (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat))) = N3.frac (-16996945185661975786978088274511831153634657993166312829469471548742236482130380043026735191648670977521549114478531829020720006954708485188868793875535891895773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60680734253 : Int) * 1099511627776 - (-121361468507 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G037082P05AtanUp - q11EdgeS002G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16996945185661975786978088274511831153634657993166312829469471548742236482130380043026735191648670977521549114478531829020720006954708485188868793875535891895773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) + (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P05AtanUp - q11EdgeS002G037082P05AtanDown)) = N3.frac (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G037082P05AtanSeries.lo = N3.frac (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae73f68eb042bf45
  have hBridge53 : q11EdgeS002G037082P05AtanSeries.hi = N3.frac (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c30d1d2fe920b8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) - (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat))) = q11EdgeS002G037082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G037082P05AtanDown * q11EdgeS002G037082P05AtanH0) + (((-q11EdgeS002G037082P05AtanDown) * q11EdgeS002G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P05AtanUp - q11EdgeS002G037082P05AtanDown)) = q11EdgeS002G037082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_29f4f38763c5c6ab : q11EdgeS002G037082P05AtanShifted.lo = N3.frac (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1eca14f733620bc : q11EdgeS002G037082P05AtanShifted.hi = N3.frac (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanShifted_exact : atanS q11EdgeS002G037082P05AtanReduced = q11EdgeS002G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P05AtanReduced q11EdgeS002G037082P05AtanRatio q11EdgeS002G037082P05AtanIndex q11EdgeS002G037082P05AtanSeries q11EdgeS002G037082P05AtanShifted
    q11EdgeS002G037082P05AtanIndex_exact q11EdgeS002G037082P05AtanRatio_exact q11EdgeS002G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082P05AtanSeries.lo = N3.frac (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae73f68eb042bf45
  have hBridge9 : q11EdgeS002G037082P05AtanSeries.hi = N3.frac (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59c30d1d2fe920b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16996945185670561649539610420802809877994298416172833643507688422262240645386034416413557255067494919037355166139590609981053377756208183958161098643810264181283 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G037082P05AtanSeries.lo) = N3.frac (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16996945185521356623529104404449247106418624816923867226133127923251785756884055173051598849290351789109054118637637424908356245626383031124395253063914050917853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G037082P05AtanSeries.hi) = N3.frac (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082P05AtanShifted.lo = N3.frac (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f4f38763c5c6ab
  have hBridge21 : q11EdgeS002G037082P05AtanShifted.hi = N3.frac (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1eca14f733620bc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G037082P05AtanSeries.lo) = q11EdgeS002G037082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G037082P05AtanSeries.hi) = q11EdgeS002G037082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5b922081d2cab0f4 : q11EdgeS002G037082P05AtanPositive.lo = N3.frac (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c6332e9c9da4576 : q11EdgeS002G037082P05AtanPositive.hi = N3.frac (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P05AtanPositive_exact : atanP q11EdgeS002G037082P05AtanMagnitude = q11EdgeS002G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P05AtanMagnitude q11EdgeS002G037082P05AtanReduced q11EdgeS002G037082P05AtanShifted q11EdgeS002G037082P05AtanPositive
    q11EdgeS002G037082P05AtanReduced_exact q11EdgeS002G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05AtanMagnitude = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt7 : (1 : Int) * 517346214475000000000 < (3807570436285080045037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3290224221810080045036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P05AtanShifted.lo = N3.frac (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f4f38763c5c6ab
  have hBridge24 : q11EdgeS002G037082P05AtanShifted.hi = N3.frac (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1eca14f733620bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1991252438332841788911791397766766273085672269517540281894881167650390241904635404776158859509058010619786715444968854185090970669057862898446865079978101040111936455584879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P05AtanShifted.hi) = N3.frac (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1991252438318612488763806814202566245029810479743257084983406728782305326679782571039646561070671995033299732478016682334729199612267090643116969533127567603912042780317347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P05AtanShifted.lo) = N3.frac (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P05AtanPositive.lo = N3.frac (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b922081d2cab0f4
  have hBridge46 : q11EdgeS002G037082P05AtanPositive.hi = N3.frac (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6332e9c9da4576
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P05AtanShifted.hi) = q11EdgeS002G037082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P05AtanShifted.lo) = q11EdgeS002G037082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P05AtanValue_exact : atanI q11EdgeS002G037082P05AtanArgument = q11EdgeS002G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P05AtanArgument q11EdgeS002G037082P05AtanMagnitude q11EdgeS002G037082P05AtanPositive q11EdgeS002G037082P05AtanValue
    q11EdgeS002G037082P05AtanMagnitude_exact q11EdgeS002G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05AtanArgument = N3.frac (3807570436285080045037) (517346214475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (517346214475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517346214474999999999 rfl
  have hInt7 : (0 : Int) * 517346214475000000000 ≤ (3807570436285080045037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807570436285080045037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P05AtanPositive.lo = N3.frac (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b922081d2cab0f4
  have hBridge10 : q11EdgeS002G037082P05AtanPositive.hi = N3.frac (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c6332e9c9da4576
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1578624120000 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6357977681631724419700298510599806149625142824977428579617338199459456451997271869752434287214638223997020821556518512628189179607490130875602282964508278472957197164899991552 rfl
  have hInt13 : (21170120540127655141061177230098632183843760544414386275992901159022226912280066247832447088190829340866890110552884240225138244790674232508656906898636843103372983276561132877 : Int) * 1099511627776 < ((1578624120000 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8387010311636446633774114478760114231534721271423556764610147768129578233907584662719255843667397051889148247096075827232829952503450622133116069561835913527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P05AtanPositive.lo) = N3.frac (1578624120000) 1099511627776 := root129_rdn_cert (1578624120000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1578624120002 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7258270737248789276732266593685633733154129321431041965018034201748739945091430406852523443474287981759525701760955929696215276940388060248463910844779251613317128443444330495 rfl
  have hInt17 : (21170120540141884441282886753629173067166994399135469074810174918372316754226056511406904560058739639115735544174246588454930861190727976463291898106042080304616468714460385971 : Int) * 1099511627776 ≤ (1578624120002 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7486717256019381776742146395674286648005734774969943379209451765840294740813426125619166687407747294126643366891638410164803855170552692760254441681564940386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G037082P05AtanPositive.hi) = N3.frac (1578624120002) 1099511627776 := root129_rup_cert (1578624120002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P05AtanValue.lo = N3.frac (24666001875) (17179869184) := rfl
  have hBridge20 : q11EdgeS002G037082P05AtanValue.hi = N3.frac (789312060001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1578624120000 : Int) * 17179869184 = (24666001875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P05AtanPositive.lo) = q11EdgeS002G037082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1578624120002 : Int) * 549755813888 = (789312060001 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P05AtanPositive.hi) = q11EdgeS002G037082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P05 : EV := ⟨⟨((-318256999425 : Rat) / 549755813888), ((-636513998847 : Rat) / 1099511627776)⟩, ⟨((927359474609 : Rat) / 2199023255552), ((927359474611 : Rat) / 2199023255552)⟩, ⟨((24666001875 : Rat) / 17179869184), ((789312060001 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G037082P05AtU_exact : edge q11EdgeS002G037082P05U q11EdgeS002G037082Y = q11EdgeS002G037082P05 := by
  refine q11Edge082_exact q11EdgeS002G037082P05U q11EdgeS002G037082Y q11EdgeS002G037082P05LogArgument q11EdgeS002G037082P05AtanArgument q11EdgeS002G037082P05LogValue q11EdgeS002G037082P05AtanValue q11EdgeS002G037082P05
    q11EdgeS002G037082P05LogArgument_exact q11EdgeS002G037082P05AtanArgument_exact q11EdgeS002G037082P05LogValue_exact q11EdgeS002G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P05U = N3.frac (3807570436285080045037) (2520415103116387002500) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (2520415103116387002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520415103116387002499 rfl
  have hInt18 : (0 : Int) * 2520415103116387002500 ≤ (3807570436285080045037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807570436285080045037 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P05LogValue.lo = N3.frac (927359474609) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082P05LogValue.hi = N3.frac (927359474611) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (927359474609 : Int) * (2199023255552 : Int) = (927359474609 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) = N3.frac (927359474609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (927359474611 : Int) * (2199023255552 : Int) = (927359474611 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) = N3.frac (927359474611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P05AtanValue.lo = N3.frac (24666001875) (17179869184) := rfl
  have hBridge37 : q11EdgeS002G037082P05AtanValue.hi = N3.frac (789312060001) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((927359474609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271663780943 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1271663780943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3807570436285080045037 : Int) * (-1271663780943 : Int) * (5542451425397427126997488762880000 : Int) = (-4841949417213072969091152142329891 : Int) * 2520415103116387002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4841949417213072969091152142329891) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135313755502866873217712128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (24666001875 : Int) * (135313755502866873217712128 : Int) = (39877695925826569189453125 : Int) * 1008166041246554801 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.lo) = N3.frac (39877695925826569189453125) (135313755502866873217712128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135313755502866873217712128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4841949417213072969091152142329891 : Int) * 135313755502866873217712128 + (39877695925826569189453125 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-3208558992091216695091152142329891 : Int) * 5542451425397427126997488762880000 * 135313755502866873217712128 := rfl
  have hBridge57 : ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.lo)) = N3.frac (-3208558992091216695091152142329891) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((927359474611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271663780941 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1271663780941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2520415103116387002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3807570436285080045037 : Int) * (-1271663780941 : Int) * (5542451425397427126997488762880000 : Int) = (-4841949417205457828218581982239817 : Int) * 2520415103116387002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4841949417205457828218581982239817) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (789312060001 : Int) * (4330040176091739942966788096 : Int) = (1276086269628066920982734375 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.hi) = N3.frac (1276086269628066920982734375) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4841949417205457828218581982239817 : Int) * 4330040176091739942966788096 + (1276086269628066920982734375 : Int) * 5542451425397427126997488762880000) * (5542451425397427126997488762880000 : Int) = (-3208558992081532169360681982239817 : Int) * 5542451425397427126997488762880000 * 4330040176091739942966788096 := rfl
  have hBridge77 : ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.hi)) = N3.frac (-3208558992081532169360681982239817) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-636513998850 : Int) * 5542451425397427126997488762880000 ≤ (-3208558992091216695091152142329891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2063212414618605660280156097347584 rfl
  have hInt80 : (-3208558992091216695091152142329891 : Int) * 1099511627776 < ((-636513998850 : Int)+1) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3479239010778821466717332665532415 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.lo))) = N3.frac (-636513998850) 1099511627776 := root129_rdn_cert (-636513998850 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5542451425397427126997488762880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-636513998847 : Int)-1) * 5542451425397427126997488762880000 < (-3208558992081532169360681982239817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1626558213971552568717753091883007 rfl
  have hInt84 : (-3208558992081532169360681982239817 : Int) * 1099511627776 ≤ (-636513998847 : Int) * 5542451425397427126997488762880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3915893211425874558279735670996992 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.hi))) = N3.frac (-636513998847) 1099511627776 := root129_rup_cert (-636513998847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P05.g.lo = N3.frac (-318256999425) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-636513998850 : Int) * 549755813888 = (-318256999425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.lo))) = q11EdgeS002G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P05.g.hi = N3.frac (-636513998847) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-636513998847 : Int) * 1099511627776 = (-636513998847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P05AtanValue.hi))) = q11EdgeS002G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P05.l.lo = N3.frac (927359474609) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927359474609 : Int) * 2199023255552 = (927359474609 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.lo) = q11EdgeS002G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P05.l.hi = N3.frac (927359474611) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (927359474611 : Int) * 2199023255552 = (927359474611 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P05LogValue.hi) = q11EdgeS002G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P05.a.lo = N3.frac (24666001875) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24666001875 : Int) * 17179869184 = (24666001875 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS002G037082P05AtanValue.lo = q11EdgeS002G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P05.a.hi = N3.frac (789312060001) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (789312060001 : Int) * 549755813888 = (789312060001 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G037082P05AtanValue.hi = q11EdgeS002G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P05_exact : edge (q11EdgeS002G037082X - pinnedEdge 5) q11EdgeS002G037082Y = q11EdgeS002G037082P05 := by
  rw [q11EdgeS002G037082P05U_exact]
  exact q11EdgeS002G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
