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
def q11EdgeS003G022082P07U : Rat := ((784431862433962363763 : Rat) / 637894555807745950625)
def q11EdgeS003G022082P07LogArgument : Rat := ((657596059371240191572737729074770335520169 : Rat) / 406909464329161513106426214501084937890625)
def q11EdgeS003G022082P07AtanArgument : Rat := ((784431862433962363763 : Rat) / 205578969181250000000)
theorem q11EdgeS003G022082P07U_exact : q11EdgeS003G022082X - pinnedEdge 7 = q11EdgeS003G022082P07U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (36 : Int) * 5103156446461967605000) * (637894555807745950625 : Int) = (784431862433962363763 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 7) = N3.frac (784431862433962363763) (637894555807745950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P07U = N3.frac (784431862433962363763) (637894555807745950625) := rfl
  have hInt9 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (784431862433962363763 : Int) * 637894555807745950625 = (784431862433962363763 : Int) * 637894555807745950625 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 7) = q11EdgeS003G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P07LogArgument_exact : q11EdgeS003G022082P07U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P07LogArgument := by
  have hBridge1 : q11EdgeS003G022082P07U = N3.frac (784431862433962363763) (637894555807745950625) := rfl
  have hInt2 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (784431862433962363763 : Int) * (784431862433962363763 : Int) * (406909464329161513106426214501084937890625 : Int) = (615333346801614854277386166574770335520169 : Int) * 637894555807745950625 * 637894555807745950625 := rfl
  have hBridge6 : (q11EdgeS003G022082P07U * q11EdgeS003G022082P07U) = N3.frac (615333346801614854277386166574770335520169) (406909464329161513106426214501084937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07U ^ 2) = (q11EdgeS003G022082P07U * q11EdgeS003G022082P07U) := pow_two q11EdgeS003G022082P07U
  have hBridge8 : (q11EdgeS003G022082P07U ^ 2) = N3.frac (615333346801614854277386166574770335520169) (406909464329161513106426214501084937890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((615333346801614854277386166574770335520169 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 406909464329161513106426214501084937890625) * (406909464329161513106426214501084937890625 : Int) = (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P07U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P07LogArgument = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := rfl
  have hInt23 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 = (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 := rfl
  have hBridge26 : ((q11EdgeS003G022082P07U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P07AtanArgument_exact : q11EdgeS003G022082P07U / q11EdgeS003G022082Y = q11EdgeS003G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P07U = N3.frac (784431862433962363763) (637894555807745950625) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (784431862433962363763 : Int) * 1020631289292393521 * (205578969181250000000 : Int) = (784431862433962363763 : Int) * 637894555807745950625 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P07U / q11EdgeS003G022082Y) = N3.frac (784431862433962363763) (205578969181250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P07AtanArgument = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hInt10 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784431862433962363763 : Int) * 205578969181250000000 = (784431862433962363763 : Int) * 205578969181250000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P07U / q11EdgeS003G022082Y) = q11EdgeS003G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P07LogK : Int := 1
def q11EdgeS003G022082P07LogDown : Rat := ((888446419955 : Rat) / 1099511627776)
def q11EdgeS003G022082P07LogUp : Rat := ((222111604989 : Rat) / 274877906944)
def q11EdgeS003G022082P07LogY : Rat := ((-211065207821 : Rat) / 1987958047731)
theorem q11EdgeS003G022082P07LogK_exact : logRed q11EdgeS003G022082P07LogArgument = q11EdgeS003G022082P07LogK := by
  have hBridge1 : q11EdgeS003G022082P07LogArgument = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := rfl
  have hInt2 : (406909464329161513106426214501084937890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-37907131455002837928030456301734527187696 : Int) * 657596059371240191572737729074770335520169 + (61260753194751868889913311664408345940273 : Int) * 406909464329161513106426214501084937890625 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P07LogArgument.num = (657596059371240191572737729074770335520169 : Int) ∧ q11EdgeS003G022082P07LogArgument.den = (406909464329161513106426214501084937890625 : Nat) := N3.canonical hInt2 (-37907131455002837928030456301734527187696) (61260753194751868889913311664408345940273) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 657596059371240191572737729074770335520169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (657596059371240191572737729074770335520169 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 657596059371240191572737729074770335520169 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 406909464329161513106426214501084937890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (406909464329161513106426214501084937890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 406909464329161513106426214501084937890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (657596059371240191572737729074770335520169 : Int) * 1 * (406909464329161513106426214501084937890625 : Int) = (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P07LogArgument / pow2z (0 : Int)) = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406909464329161513106426214501084937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406909464329161513106426214501084937890624 rfl
  have hInt41 : (4 : Int) * 406909464329161513106426214501084937890625 < (657596059371240191572737729074770335520169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345150320797074522292508329219971254998006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 657596059371240191572737729074770335520169 : Int) - (Nat.log2 406909464329161513106426214501084937890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G022082P07LogDown_exact : rdn (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK) = q11EdgeS003G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogArgument = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := rfl
  have hInt10 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813818928658323026212852429002169875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (657596059371240191572737729074770335520169 : Int) * 1 * (813818928658323026212852429002169875781250 : Int) = (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK) = N3.frac (657596059371240191572737729074770335520169) (813818928658323026212852429002169875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813818928658323026212852429002169875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (888446419955 : Int) * 813818928658323026212852429002169875781250 ≤ (657596059371240191572737729074770335520169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254798063264575644026774956540067653770394 rfl
  have hInt18 : (657596059371240191572737729074770335520169 : Int) * 1099511627776 < ((888446419955 : Int)+1) * 813818928658323026212852429002169875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559020865393747382186077472462102222010855 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK)) = N3.frac (888446419955) 1099511627776 := root129_rdn_cert (888446419955 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P07LogDown = N3.frac (888446419955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (888446419955 : Int) * 1099511627776 = (888446419955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK)) = q11EdgeS003G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P07LogUp_exact : rup (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK) = q11EdgeS003G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogArgument = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := rfl
  have hInt10 : (406909464329161513106426214501084937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813818928658323026212852429002169875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (657596059371240191572737729074770335520169 : Int) * 1 * (813818928658323026212852429002169875781250 : Int) = (657596059371240191572737729074770335520169 : Int) * 406909464329161513106426214501084937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK) = N3.frac (657596059371240191572737729074770335520169) (813818928658323026212852429002169875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813818928658323026212852429002169875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((888446419956 : Int)-1) * 813818928658323026212852429002169875781250 < (657596059371240191572737729074770335520169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254798063264575644026774956540067653770393 rfl
  have hInt18 : (657596059371240191572737729074770335520169 : Int) * 1099511627776 ≤ (888446419956 : Int) * 813818928658323026212852429002169875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 559020865393747382186077472462102222010856 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK)) = N3.frac (888446419956) 1099511627776 := root129_rup_cert (888446419956 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P07LogUp = N3.frac (222111604989) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (888446419956 : Int) * 274877906944 = (222111604989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P07LogArgument / pow2z q11EdgeS003G022082P07LogK)) = q11EdgeS003G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P07LogY_exact : logCoordinate q11EdgeS003G022082P07LogDown = q11EdgeS003G022082P07LogY := by
  have hBridge1 : q11EdgeS003G022082P07LogDown = N3.frac (888446419955) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((888446419955 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-211065207821 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P07LogDown - (1 : Rat)) = N3.frac (-211065207821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((888446419955 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1987958047731 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P07LogDown + (1 : Rat)) = N3.frac (1987958047731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-211065207821 : Int) * 1099511627776 * (1987958047731 : Int) = (-211065207821 : Int) * 1099511627776 * (1987958047731 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P07LogDown - (1 : Rat)) / (q11EdgeS003G022082P07LogDown + (1 : Rat))) = N3.frac (-211065207821) (1987958047731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P07LogDown = ((q11EdgeS003G022082P07LogDown - (1 : Rat)) / (q11EdgeS003G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P07LogDown = N3.frac (-211065207821) (1987958047731) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt23 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-211065207821 : Int) * 1987958047731 = (-211065207821 : Int) * 1987958047731 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P07LogDown = q11EdgeS003G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P07LogH0 : Rat := ((124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044 : Rat) / 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795)
def q11EdgeS003G022082P07LogH1 : Rat := ((10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689 : Rat) / 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595)
def q11EdgeS003G022082P07LogH2 : Rat := ((1597078586148012571802690806591471155215700822699924265242517949909112767264 : Rat) / 7921050201236470161826344977232472122716980190642620756622027629122483301395)
def q11EdgeS003G022082P07LogH3 : Rat := ((57773166590951478428364538455312201622385221096717 : Rat) / 400865177165575197691087499217472468793086253782239)
def q11EdgeS003G022082P07LogH4 : Rat := ((1624914292314653144179420 : Rat) / 14490583064974312538910657)
def q11EdgeS003G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P07LogP1 : Rat := ((44548521952521919568041 : Rat) / 3951977199538448874248361)
def q11EdgeS003G022082P07LogP2 : Rat := ((1984570808154327380972378092307568104028577681 : Rat) / 15618123785671760949003409060421005277652711186321)
def q11EdgeS003G022082P07LogP3 : Rat := ((88409696213397220273981337377949582434541810027135537927187133492921 : Rat) / 61722469100543923338906584238175107449742702784228213687963851655499869881)
def q11EdgeS003G022082P07LogP4 : Rat := ((3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761 : Rat) / 243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041)
def q11EdgeS003G022082P07LogP5 : Rat := ((175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201 : Rat) / 963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801)
def q11EdgeS003G022082P07LogP6 : Rat := ((7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241 : Rat) / 3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161)
theorem q11EdgeS003G022082P07LogH6_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 6 0 = q11EdgeS003G022082P07LogH6 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P07LogH5_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 5 1 = q11EdgeS003G022082P07LogH5 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3951977199538448874248361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH6)) = q11EdgeS003G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 5 0 q11EdgeS003G022082P07LogH6 q11EdgeS003G022082P07LogH5 q11EdgeS003G022082P07LogH6_exact hBridge32
theorem q11EdgeS003G022082P07LogH4_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 4 2 = q11EdgeS003G022082P07LogH4 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH4 = N3.frac (1624914292314653144179420) (14490583064974312538910657) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43471749194922937616731971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (1 : Int) * (43471749194922937616731971 : Int) = (44548521952521919568041 : Int) * 3951977199538448874248361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH5) = N3.frac (44548521952521919568041) (43471749194922937616731971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43471749194922937616731971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14490583064974312538910657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43471749194922937616731971 + (44548521952521919568041 : Int) * 9) * (14490583064974312538910657 : Int) = (1624914292314653144179420 : Int) * 9 * 43471749194922937616731971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH5)) = N3.frac (1624914292314653144179420) (14490583064974312538910657) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14490583064974312538910657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14490583064974312538910657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1624914292314653144179420 : Int) * 14490583064974312538910657 = (1624914292314653144179420 : Int) * 14490583064974312538910657 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH5)) = q11EdgeS003G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 4 1 q11EdgeS003G022082P07LogH5 q11EdgeS003G022082P07LogH4 q11EdgeS003G022082P07LogH5_exact hBridge32
theorem q11EdgeS003G022082P07LogH3_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 3 3 = q11EdgeS003G022082P07LogH3 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH3 = N3.frac (57773166590951478428364538455312201622385221096717) (400865177165575197691087499217472468793086253782239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH4 = N3.frac (1624914292314653144179420) (14490583064974312538910657) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14490583064974312538910657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57266453880796456813012499888210352684726607683177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (1624914292314653144179420 : Int) * (57266453880796456813012499888210352684726607683177 : Int) = (72387530022145945050291223871692705379801916220 : Int) * 3951977199538448874248361 * 14490583064974312538910657 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH4) = N3.frac (72387530022145945050291223871692705379801916220) (57266453880796456813012499888210352684726607683177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57266453880796456813012499888210352684726607683177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400865177165575197691087499217472468793086253782239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57266453880796456813012499888210352684726607683177 + (72387530022145945050291223871692705379801916220 : Int) * 7) * (400865177165575197691087499217472468793086253782239 : Int) = (57773166590951478428364538455312201622385221096717 : Int) * 7 * 57266453880796456813012499888210352684726607683177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH4)) = N3.frac (57773166590951478428364538455312201622385221096717) (400865177165575197691087499217472468793086253782239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400865177165575197691087499217472468793086253782239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400865177165575197691087499217472468793086253782239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57773166590951478428364538455312201622385221096717 : Int) * 400865177165575197691087499217472468793086253782239 = (57773166590951478428364538455312201622385221096717 : Int) * 400865177165575197691087499217472468793086253782239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH4)) = q11EdgeS003G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 3 2 q11EdgeS003G022082P07LogH4 q11EdgeS003G022082P07LogH3 q11EdgeS003G022082P07LogH4_exact hBridge32
theorem q11EdgeS003G022082P07LogH2_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 2 4 = q11EdgeS003G022082P07LogH2 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH2 = N3.frac (1597078586148012571802690806591471155215700822699924265242517949909112767264) (7921050201236470161826344977232472122716980190642620756622027629122483301395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH3 = N3.frac (57773166590951478428364538455312201622385221096717) (400865177165575197691087499217472468793086253782239) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400865177165575197691087499217472468793086253782239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1584210040247294032365268995446494424543396038128524151324405525824496660279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (57773166590951478428364538455312201622385221096717 : Int) * (1584210040247294032365268995446494424543396038128524151324405525824496660279 : Int) = (2573709180143707887484362228995346134460956914280022783622484816923221397 : Int) * 3951977199538448874248361 * 400865177165575197691087499217472468793086253782239 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH3) = N3.frac (2573709180143707887484362228995346134460956914280022783622484816923221397) (1584210040247294032365268995446494424543396038128524151324405525824496660279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1584210040247294032365268995446494424543396038128524151324405525824496660279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7921050201236470161826344977232472122716980190642620756622027629122483301395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1584210040247294032365268995446494424543396038128524151324405525824496660279 + (2573709180143707887484362228995346134460956914280022783622484816923221397 : Int) * 5) * (7921050201236470161826344977232472122716980190642620756622027629122483301395 : Int) = (1597078586148012571802690806591471155215700822699924265242517949909112767264 : Int) * 5 * 1584210040247294032365268995446494424543396038128524151324405525824496660279 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH3)) = N3.frac (1597078586148012571802690806591471155215700822699924265242517949909112767264) (7921050201236470161826344977232472122716980190642620756622027629122483301395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7921050201236470161826344977232472122716980190642620756622027629122483301395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7921050201236470161826344977232472122716980190642620756622027629122483301395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1597078586148012571802690806591471155215700822699924265242517949909112767264 : Int) * 7921050201236470161826344977232472122716980190642620756622027629122483301395 = (1597078586148012571802690806591471155215700822699924265242517949909112767264 : Int) * 7921050201236470161826344977232472122716980190642620756622027629122483301395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH3)) = q11EdgeS003G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 2 3 q11EdgeS003G022082P07LogH3 q11EdgeS003G022082P07LogH2 q11EdgeS003G022082P07LogH3_exact hBridge32
theorem q11EdgeS003G022082P07LogH1_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 1 5 = q11EdgeS003G022082P07LogH1 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH1 = N3.frac (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689) (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH2 = N3.frac (1597078586148012571802690806591471155215700822699924265242517949909112767264) (7921050201236470161826344977232472122716980190642620756622027629122483301395) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7921050201236470161826344977232472122716980190642620756622027629122483301395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (1597078586148012571802690806591471155215700822699924265242517949909112767264 : Int) * (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) = (71147490454917407741934049337674636936559149895996925876458414295158935795827523990027985045409824 : Int) * 3951977199538448874248361 * 7921050201236470161826344977232472122716980190642620756622027629122483301395 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH2) = N3.frac (71147490454917407741934049337674636936559149895996925876458414295158935795827523990027985045409824) (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 + (71147490454917407741934049337674636936559149895996925876458414295158935795827523990027985045409824 : Int) * 3) * (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) = (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689 : Int) * 3 * 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH2)) = N3.frac (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689) (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689 : Int) * 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 = (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689 : Int) * 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH2)) = q11EdgeS003G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 1 4 q11EdgeS003G022082P07LogH2 q11EdgeS003G022082P07LogH1 q11EdgeS003G022082P07LogH2_exact hBridge32
theorem q11EdgeS003G022082P07LogH0_exact : hsum (q11EdgeS003G022082P07LogY ^ 2) 0 6 = q11EdgeS003G022082P07LogH0 := by
  have hBridge1 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt2 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge6 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge8 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P07LogH0 = N3.frac (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044) (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P07LogH1 = N3.frac (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689) (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595) := rfl
  have hInt19 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44548521952521919568041 : Int) * (10505750754350241491242629470314404021526015402948694326201897698088636648997353870097171136527997689 : Int) * (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) = (468015668107895449464780382657236748752220288096725245945293983487776140194351231143111285416351429297294514518345526257249 : Int) * 3951977199538448874248361 * 31303809791685972250502086262930188153768368759158092200976317851380433139604579038321429454447763595 := rfl
  have hBridge23 : ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH1) = N3.frac (468015668107895449464780382657236748752220288096725245945293983487776140194351231143111285416351429297294514518345526257249) (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 + (468015668107895449464780382657236748752220288096725245945293983487776140194351231143111285416351429297294514518345526257249 : Int) * 1) * (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) = (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044 : Int) * 1 * 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH1)) = N3.frac (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044) (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044 : Int) * 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 = (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044 : Int) * 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P07LogY ^ 2) * q11EdgeS003G022082P07LogH1)) = q11EdgeS003G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 0 5 q11EdgeS003G022082P07LogH1 q11EdgeS003G022082P07LogH0 q11EdgeS003G022082P07LogH1_exact hBridge32
theorem q11EdgeS003G022082P07LogP0_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P07LogP0 := by
  have hBridge1 : q11EdgeS003G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P07LogP1_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P07LogP1 := by
  have hBridge1 : q11EdgeS003G022082P07LogP1 = N3.frac (44548521952521919568041) (3951977199538448874248361) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (44548521952521919568041 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP0 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44548521952521919568041 : Int) * 3951977199538448874248361 = (44548521952521919568041 : Int) * 3951977199538448874248361 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP0 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 0 q11EdgeS003G022082P07LogP0 q11EdgeS003G022082P07LogP1 q11EdgeS003G022082P07LogP0_exact hBridge19
theorem q11EdgeS003G022082P07LogP2_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P07LogP2 := by
  have hBridge1 : q11EdgeS003G022082P07LogP2 = N3.frac (1984570808154327380972378092307568104028577681) (15618123785671760949003409060421005277652711186321) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP1 = N3.frac (44548521952521919568041) (3951977199538448874248361) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15618123785671760949003409060421005277652711186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44548521952521919568041 : Int) * (44548521952521919568041 : Int) * (15618123785671760949003409060421005277652711186321 : Int) = (1984570808154327380972378092307568104028577681 : Int) * 3951977199538448874248361 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP1 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (1984570808154327380972378092307568104028577681) (15618123785671760949003409060421005277652711186321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15618123785671760949003409060421005277652711186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15618123785671760949003409060421005277652711186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1984570808154327380972378092307568104028577681 : Int) * 15618123785671760949003409060421005277652711186321 = (1984570808154327380972378092307568104028577681 : Int) * 15618123785671760949003409060421005277652711186321 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP1 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 1 q11EdgeS003G022082P07LogP1 q11EdgeS003G022082P07LogP2 q11EdgeS003G022082P07LogP1_exact hBridge19
theorem q11EdgeS003G022082P07LogP3_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P07LogP3 := by
  have hBridge1 : q11EdgeS003G022082P07LogP3 = N3.frac (88409696213397220273981337377949582434541810027135537927187133492921) (61722469100543923338906584238175107449742702784228213687963851655499869881) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP2 = N3.frac (1984570808154327380972378092307568104028577681) (15618123785671760949003409060421005277652711186321) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (15618123785671760949003409060421005277652711186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61722469100543923338906584238175107449742702784228213687963851655499869881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1984570808154327380972378092307568104028577681 : Int) * (44548521952521919568041 : Int) * (61722469100543923338906584238175107449742702784228213687963851655499869881 : Int) = (88409696213397220273981337377949582434541810027135537927187133492921 : Int) * 15618123785671760949003409060421005277652711186321 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP2 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (88409696213397220273981337377949582434541810027135537927187133492921) (61722469100543923338906584238175107449742702784228213687963851655499869881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61722469100543923338906584238175107449742702784228213687963851655499869881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61722469100543923338906584238175107449742702784228213687963851655499869881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88409696213397220273981337377949582434541810027135537927187133492921 : Int) * 61722469100543923338906584238175107449742702784228213687963851655499869881 = (88409696213397220273981337377949582434541810027135537927187133492921 : Int) * 61722469100543923338906584238175107449742702784228213687963851655499869881 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP2 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 2 q11EdgeS003G022082P07LogP2 q11EdgeS003G022082P07LogP3 q11EdgeS003G022082P07LogP2_exact hBridge19
theorem q11EdgeS003G022082P07LogP4_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P07LogP4 := by
  have hBridge1 : q11EdgeS003G022082P07LogP4 = N3.frac (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761) (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP3 = N3.frac (88409696213397220273981337377949582434541810027135537927187133492921) (61722469100543923338906584238175107449742702784228213687963851655499869881) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (61722469100543923338906584238175107449742702784228213687963851655499869881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88409696213397220273981337377949582434541810027135537927187133492921 : Int) * (44548521952521919568041 : Int) * (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 : Int) = (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761 : Int) * 61722469100543923338906584238175107449742702784228213687963851655499869881 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP3 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761) (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761 : Int) * 243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 = (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761 : Int) * 243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP3 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 3 q11EdgeS003G022082P07LogP3 q11EdgeS003G022082P07LogP4 q11EdgeS003G022082P07LogP3_exact hBridge19
theorem q11EdgeS003G022082P07LogP5_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P07LogP5 := by
  have hBridge1 : q11EdgeS003G022082P07LogP5 = N3.frac (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201) (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP4 = N3.frac (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761) (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3938521292578320094329569373182451561110014360678173609675741456464863286324590331851337761 : Int) * (44548521952521919568041 : Int) * (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 : Int) = (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201 : Int) * 243925790584566017536379892957897570029363912409024095072542736504263115373542174324582567177515041 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP4 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201) (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201 : Int) * 963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 = (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201 : Int) * 963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP4 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 4 q11EdgeS003G022082P07LogP4 q11EdgeS003G022082P07LogP5 q11EdgeS003G022082P07LogP4_exact hBridge19
theorem q11EdgeS003G022082P07LogP6_exact : (q11EdgeS003G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P07LogP6 := by
  have hBridge1 : q11EdgeS003G022082P07LogP6 = N3.frac (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241) (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161) := rfl
  have hBridge2 : q11EdgeS003G022082P07LogP5 = N3.frac (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201) (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801) := rfl
  have hBridge3 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hInt4 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge8 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge10 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge9.trans hBridge8
  have hInt11 : (963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175455302262900298733266289746719242692031072481962807467511307021380183146544411449178934934991164520049112096201 : Int) * (44548521952521919568041 : Int) * (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 : Int) = (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241 : Int) * 963989162769595349954408517168173271814325264898459929531233647698410016316855998049184695432296729285740141911288647097801 * 3951977199538448874248361 := rfl
  have hBridge15 : (q11EdgeS003G022082P07LogP5 * (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241) (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241 : Int) * 3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 = (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241 : Int) * 3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 := rfl
  have hBridge19 : (q11EdgeS003G022082P07LogP5 * (q11EdgeS003G022082P07LogY ^ 2)) = q11EdgeS003G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07LogY ^ 2) 5 q11EdgeS003G022082P07LogP5 q11EdgeS003G022082P07LogP6 q11EdgeS003G022082P07LogP5_exact hBridge19
def q11EdgeS003G022082P07LogPositive : QI := ⟨((527765731911 : Rat) / 1099511627776), ((263882865957 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P07LogPositive_exact : logPos q11EdgeS003G022082P07LogArgument q11EdgeS003G022082P07LogK = q11EdgeS003G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P07LogArgument q11EdgeS003G022082P07LogK q11EdgeS003G022082P07LogDown q11EdgeS003G022082P07LogUp q11EdgeS003G022082P07LogY q11EdgeS003G022082P07LogH0 q11EdgeS003G022082P07LogP6 q11EdgeS003G022082P07LogPositive
    q11EdgeS003G022082P07LogDown_exact q11EdgeS003G022082P07LogUp_exact q11EdgeS003G022082P07LogY_exact q11EdgeS003G022082P07LogH0_exact q11EdgeS003G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07LogDown = N3.frac (888446419955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P07LogUp = N3.frac (222111604989) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G022082P07LogY = N3.frac (-211065207821) (1987958047731) := rfl
  have hBridge7 : q11EdgeS003G022082P07LogH0 = N3.frac (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044) (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795) := rfl
  have hBridge8 : q11EdgeS003G022082P07LogP6 = N3.frac (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241) (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (888446419955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888446419954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1987958047731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1987958047730 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-211065207821 : Int) * 1 < (0 : Int) * 1987958047731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211065207820 rfl
  have hBridge16 : q11EdgeS003G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082P07LogY) = N3.frac (211065207821) (1987958047731) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-211065207821) (1987958047731))
  have hInt18 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-211065207821 : Int) * (124179958223539298693613873419239473298257295950065749535786945438117061567524204314121813865894431687633946059800388570475044 : Int) * (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) = (-26210068689654420052928205998760567291463256486830129064385005915674965494675348208007785408714487648197146580886073107403868266554119124 : Int) * 1987958047731 * 123711942555431403244149093036582236549505075661969024289841651454629285427329853082978702580478080258336651545282043044217795 := rfl
  have hBridge22 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0) = N3.frac (-26210068689654420052928205998760567291463256486830129064385005915674965494675348208007785408714487648197146580886073107403868266554119124) (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26210068689654420052928205998760567291463256486830129064385005915674965494675348208007785408714487648197146580886073107403868266554119124 : Int) * (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) = (-52420137379308840105856411997521134582926512973660258128770011831349930989350696416015570817428975296394293161772146214807736533108238248 : Int) * 1 * 245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) = N3.frac (-52420137379308840105856411997521134582926512973660258128770011831349930989350696416015570817428975296394293161772146214807736533108238248) (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7573450601417762965056710141965490442678400518039963004868312259674628977344531978467805909958651648766433368481220071795996231610127764756891698506545611058691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211065207821 : Int) * (7816274384545182788873827115178030904468396262371550755856712977887437972743496221926149842752811630092838447338174581973706813957112241 : Int) * (7573450601417762965056710141965490442678400518039963004868312259674628977344531978467805909958651648766433368481220071795996231610127764756891698506545611058691 : Int) = (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 1987958047731 * 3809663191867599392957156799453227506806682229026072749637987244551373725029861148508923946320396490744567273932487265688936362343422876007930954161 := rfl
  have hBridge32 : ((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) = N3.frac (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861) (7573450601417762965056710141965490442678400518039963004868312259674628977344531978467805909958651648766433368481220071795996231610127764756891698506545611058691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1987958047731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-211065207821 : Int) * (-211065207821 : Int) * (3951977199538448874248361 : Int) = (44548521952521919568041 : Int) * 1987958047731 * 1987958047731 := rfl
  have hBridge37 : (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) = N3.frac (44548521952521919568041) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082P07LogY ^ 2) = (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogY) := pow_two q11EdgeS003G022082P07LogY
  have hBridge39 : (q11EdgeS003G022082P07LogY ^ 2) = N3.frac (44548521952521919568041) (3951977199538448874248361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3951977199538448874248361 - (44548521952521919568041 : Int) * 1) * (3951977199538448874248361 : Int) = (3907428677585926954680320 : Int) * 1 * 3951977199538448874248361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2)) = N3.frac (3907428677585926954680320) (3951977199538448874248361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7573450601417762965056710141965490442678400518039963004868312259674628977344531978467805909958651648766433368481220071795996231610127764756891698506545611058691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3951977199538448874248361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7488079149777555415921653726845147734145554237442432112745281742020714293994054779737432682691494028866075802088271900040972654363796736899895216326748059729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3907428677585926954680320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 3951977199538448874248361 * (7488079149777555415921653726845147734145554237442432112745281742020714293994054779737432682691494028866075802088271900040972654363796736899895216326748059729920 : Int) = (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 7573450601417762965056710141965490442678400518039963004868312259674628977344531978467805909958651648766433368481220071795996231610127764756891698506545611058691 * (3907428677585926954680320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))) = N3.frac (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861) (7488079149777555415921653726845147734145554237442432112745281742020714293994054779737432682691494028866075802088271900040972654363796736899895216326748059729920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7488079149777555415921653726845147734145554237442432112745281742020714293994054779737432682691494028866075802088271900040972654363796736899895216326748059729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * (3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 : Int) = (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 1 * 7488079149777555415921653726845147734145554237442432112745281742020714293994054779737432682691494028866075802088271900040972654363796736899895216326748059729920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2)))) = N3.frac (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861) (3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((222111604989 : Int) * 1099511627776 - (888446419955 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (888446419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (888446419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (888446419955 : Int) = (1 : Int) * 1099511627776 * (888446419955 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) / q11EdgeS003G022082P07LogDown) = N3.frac (1) (888446419955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52420137379308840105856411997521134582926512973660258128770011831349930989350696416015570817428975296394293161772146214807736533108238248 : Int) * 3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 - (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145) * (57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384 : Int) = (-12289676884759727634760153756518619094581615581773148334853504410435915834795358742508128747441713085477123046007998411664726656154896928558506002038994389980421 : Int) * 245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 * 3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) = N3.frac (-12289676884759727634760153756518619094581615581773148334853504410435915834795358742508128747441713085477123046007998411664726656154896928558506002038994389980421) (57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12289676884759727634760153756518619094581615581773148334853504410435915834795358742508128747441713085477123046007998411664726656154896928558506002038994389980421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384) * (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Int) = (13196920601807148246554161762742584703857433131685378927137034316284963496705984360004703646408197288996814963613428982398557715372516114228803292143277226522163966276384963639 : Int) * 57658209453287176702596733696707637552920767628306727268138669413559500063754221803978231656724504022268783676079693630315489438601234874129193165715960059920384 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogK : Rat) * L2.lo)) = N3.frac (13196920601807148246554161762742584703857433131685378927137034316284963496705984360004703646408197288996814963613428982398557715372516114228803292143277226522163966276384963639) (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52420137379308840105856411997521134582926512973660258128770011831349930989350696416015570817428975296394293161772146214807736533108238248 : Int) * 3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 + (1649743577359987875898086686612675996265182654644031002602946757575759873262352963606971153475008657437610724411210782411060229045581678527688036861 : Int) * 245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145) * (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) = (-61448384423544577662887330649704790123169725805440903545452341277778725373310126692058241380813091869750463896794600006764306820283181367519510431701707992225511 : Int) * 245934151803505031643728450941298309535587743947243384010628528120873790580454222807013393128138496343001661943322514633954315856169573145 * 3744039574888777707960826863422573867072777118721216056372640871010357146997027389868716341345747014433037901044135950020486327181898368449947608163374029864960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) = N3.frac (-61448384423544577662887330649704790123169725805440903545452341277778725373310126692058241380813091869750463896794600006764306820283181367519510431701707992225511) (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (888446419955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-61448384423544577662887330649704790123169725805440903545452341277778725373310126692058241380813091869750463896794600006764306820283181367519510431701707992225511 : Int) * 888446419955 + (1 : Int) * 288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920) * (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) = (-61448384423220088711397112605571027413574297968952578125914370400232837984223272773700756710723501134005640811999164670105295848860466938767545486348577537414887 : Int) * 288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 * 888446419955 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) / q11EdgeS003G022082P07LogDown)) = N3.frac (-61448384423220088711397112605571027413574297968952578125914370400232837984223272773700756710723501134005640811999164670105295848860466938767545486348577537414887) (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-61448384423220088711397112605571027413574297968952578125914370400232837984223272773700756710723501134005640811999164670105295848860466938767545486348577537414887 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920) * (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Int) = (13196920601862323022888156363447588818279922642068670337212961620561265340930362400881825049797540112254248433035240077476995649322407793246496046034211272967806815800747508681 : Int) * 288291047266435883512983668483538187764603838141533636340693347067797500318771109019891158283622520111343918380398468151577447193006174370645965828579800299601920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) / q11EdgeS003G022082P07LogDown)) + ((q11EdgeS003G022082P07LogK : Rat) * L2.hi)) = N3.frac (13196920601862323022888156363447588818279922642068670337212961620561265340930362400881825049797540112254248433035240077476995649322407793246496046034211272967806815800747508681) (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (527765731911 : Int) * 27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 ≤ (13196920601807148246554161762742584703857433131685378927137034316284963496705984360004703646408197288996814963613428982398557715372516114228803292143277226522163966276384963639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15898557118014029221664329055218162678955268319210812123924322324629945742711872245801720483154597960520482349819783111211362180311216536528612850105165390520400879527462436864 rfl
  have hInt115 : (13196920601807148246554161762742584703857433131685378927137034316284963496705984360004703646408197288996814963613428982398557715372516114228803292143277226522163966276384963639 : Int) * 1099511627776 < ((527765731911 : Int)+1) * 27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11595019624771985670244666428517702700817283993786398983395828724773960156218783140158968897836624431689898049922197265182666215628245588357515177675348401479599120472537563135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogK : Rat) * L2.lo))) = N3.frac (527765731911) 1099511627776 := root129_rdn_cert (527765731911 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((527765731914 : Int)-1) * 27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 < (13196920601862323022888156363447588818279922642068670337212961620561265340930362400881825049797540112254248433035240077476995649322407793246496046034211272967806815800747508681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21576711771609124703400569125195231663228155658357547986764306630478817850844182511666192811856297832098360258006217515055078604053356821217407771051294389787290147423000723455 rfl
  have hInt119 : (13196920601862323022888156363447588818279922642068670337212961620561265340930362400881825049797540112254248433035240077476995649322407793246496046034211272967806815800747508681 : Int) * 1099511627776 ≤ (527765731914 : Int) * 27493576742786014891908995483735865379772552312997211107320151049403905898930655385960689380991222392210380399741980376394028395939462124886128027780513792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5916864971176890188508426358540633716544396654639663120555844418925088048086472874294496569134924560112020141735762861338949791886105303668720256729219402212709852576999276544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) / q11EdgeS003G022082P07LogDown)) + ((q11EdgeS003G022082P07LogK : Rat) * L2.hi))) = N3.frac (527765731914) 1099511627776 := root129_rup_cert (527765731914 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082P07LogPositive.lo = N3.frac (527765731911) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082P07LogPositive.hi = N3.frac (263882865957) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (527765731911 : Int) * 1099511627776 = (527765731911 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogK : Rat) * L2.lo))) = q11EdgeS003G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (527765731914 : Int) * 549755813888 = (263882865957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082P07LogY * q11EdgeS003G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P07LogY) * q11EdgeS003G022082P07LogP6) / ((1 : Rat) - (q11EdgeS003G022082P07LogY ^ 2))))) + ((q11EdgeS003G022082P07LogUp - q11EdgeS003G022082P07LogDown) / q11EdgeS003G022082P07LogDown)) + ((q11EdgeS003G022082P07LogK : Rat) * L2.hi))) = q11EdgeS003G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082P07LogValue : QI := ⟨((527765731911 : Rat) / 1099511627776), ((263882865957 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P07LogValue_exact : logI q11EdgeS003G022082P07LogArgument = q11EdgeS003G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P07LogArgument q11EdgeS003G022082P07LogK q11EdgeS003G022082P07LogPositive q11EdgeS003G022082P07LogValue q11EdgeS003G022082P07LogK_exact q11EdgeS003G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07LogArgument = N3.frac (657596059371240191572737729074770335520169) (406909464329161513106426214501084937890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (406909464329161513106426214501084937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406909464329161513106426214501084937890624 rfl
  have hInt7 : (0 : Int) * 406909464329161513106426214501084937890625 < (657596059371240191572737729074770335520169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657596059371240191572737729074770335520168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P07LogPositive.lo = N3.frac (527765731911) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082P07LogPositive.hi = N3.frac (263882865957) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G022082P07LogValue.lo = N3.frac (527765731911) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082P07LogValue.hi = N3.frac (263882865957) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (527765731911 : Int) * 1099511627776 = (527765731911 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082P07LogPositive.lo = q11EdgeS003G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (263882865957 : Int) * 549755813888 = (263882865957 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G022082P07LogPositive.hi = q11EdgeS003G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P07AtanMagnitude : Rat := ((784431862433962363763 : Rat) / 205578969181250000000)
def q11EdgeS003G022082P07AtanReduced : Rat := ((205578969181250000000 : Rat) / 784431862433962363763)
def q11EdgeS003G022082P07AtanRatio : Rat := ((37884014291037636237 : Rat) / 3343306418917099455052)
def q11EdgeS003G022082P07AtanDown : Rat := ((1557362271 : Rat) / 137438953472)
def q11EdgeS003G022082P07AtanUp : Rat := ((12458898169 : Rat) / 1099511627776)
def q11EdgeS003G022082P07AtanIndex : Nat := 1
theorem q11EdgeS003G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P07AtanArgument = q11EdgeS003G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P07AtanArgument = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (205578969181250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205578969181249999999 rfl
  have hInt5 : (0 : Int) * 205578969181250000000 ≤ (784431862433962363763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784431862433962363763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P07AtanMagnitude = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hInt8 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784431862433962363763 : Int) * 205578969181250000000 = (784431862433962363763 : Int) * 205578969181250000000 := rfl
  have hBridge11 : q11EdgeS003G022082P07AtanArgument = q11EdgeS003G022082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P07AtanMagnitude = q11EdgeS003G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P07AtanMagnitude = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (205578969181250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205578969181249999999 rfl
  have hInt5 : (1 : Int) * 205578969181250000000 < (784431862433962363763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578852893252712363762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (205578969181250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 205578969181250000000 * (784431862433962363763 : Int) = (205578969181250000000 : Int) * 1 * (784431862433962363763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P07AtanMagnitude) = N3.frac (205578969181250000000) (784431862433962363763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P07AtanReduced = N3.frac (205578969181250000000) (784431862433962363763) := rfl
  have hInt14 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (205578969181250000000 : Int) * 784431862433962363763 = (205578969181250000000 : Int) * 784431862433962363763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P07AtanMagnitude) = q11EdgeS003G022082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P07AtanIndex_exact : atIdx q11EdgeS003G022082P07AtanReduced = q11EdgeS003G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P07AtanReduced = N3.frac (205578969181250000000) (784431862433962363763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (784431862433962363763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784431862433962363762 rfl
  have hInt12 : (1 : Int) * 784431862433962363763 ≤ (205578969181250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 860199891016037636237 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (784431862433962363763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784431862433962363762 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (205578969181250000000 : Int) * 8 < (3 : Int) * 784431862433962363763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708663833851887091288 rfl
  have hBridge25 : q11EdgeS003G022082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P07AtanIndex]
theorem q11EdgeS003G022082P07AtanRatio_exact : (q11EdgeS003G022082P07AtanReduced - (q11EdgeS003G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P07AtanReduced * ((q11EdgeS003G022082P07AtanIndex : Rat) / 4)) = q11EdgeS003G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P07AtanReduced = N3.frac (205578969181250000000) (784431862433962363763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3137727449735849455052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((205578969181250000000 : Int) * 4 - (1 : Int) * 784431862433962363763) * (3137727449735849455052 : Int) = (37884014291037636237 : Int) * 784431862433962363763 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P07AtanReduced - ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (37884014291037636237) (3137727449735849455052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205578969181250000000 : Int) * (1 : Int) * (784431862433962363763 : Int) = (51394742295312500000 : Int) * 784431862433962363763 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P07AtanReduced * ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (51394742295312500000) (784431862433962363763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 784431862433962363763 + (51394742295312500000 : Int) * 1) * (784431862433962363763 : Int) = (835826604729274863763 : Int) * 1 * 784431862433962363763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P07AtanReduced * ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (835826604729274863763) (784431862433962363763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3137727449735849455052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (784431862433962363763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3343306418917099455052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (835826604729274863763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37884014291037636237 : Int) * 784431862433962363763 * (3343306418917099455052 : Int) = (37884014291037636237 : Int) * 3137727449735849455052 * (835826604729274863763 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P07AtanReduced - ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P07AtanReduced * ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37884014291037636237) (3343306418917099455052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P07AtanRatio = N3.frac (37884014291037636237) (3343306418917099455052) := rfl
  have hInt35 : (3343306418917099455052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3343306418917099455052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37884014291037636237 : Int) * 3343306418917099455052 = (37884014291037636237 : Int) * 3343306418917099455052 := rfl
  have hBridge38 : ((q11EdgeS003G022082P07AtanReduced - ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P07AtanReduced * ((q11EdgeS003G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P07AtanDown_exact : rdn q11EdgeS003G022082P07AtanRatio = q11EdgeS003G022082P07AtanDown := by
  have hBridge1 : q11EdgeS003G022082P07AtanRatio = N3.frac (37884014291037636237) (3343306418917099455052) := rfl
  have hInt2 : 0 < (3343306418917099455052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12458898168 : Int) * 3343306418917099455052 ≤ (37884014291037636237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119147082602072174176 rfl
  have hInt4 : (37884014291037636237 : Int) * 1099511627776 < ((12458898168 : Int)+1) * 3343306418917099455052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224159336315027280875 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P07AtanRatio) = N3.frac (12458898168) 1099511627776 := root129_rdn_cert (12458898168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12458898168 : Int) * 137438953472 = (1557362271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P07AtanRatio) = q11EdgeS003G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P07AtanUp_exact : rup q11EdgeS003G022082P07AtanRatio = q11EdgeS003G022082P07AtanUp := by
  have hBridge1 : q11EdgeS003G022082P07AtanRatio = N3.frac (37884014291037636237) (3343306418917099455052) := rfl
  have hInt2 : 0 < (3343306418917099455052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12458898169 : Int)-1) * 3343306418917099455052 < (37884014291037636237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119147082602072174175 rfl
  have hInt4 : (37884014291037636237 : Int) * 1099511627776 ≤ (12458898169 : Int) * 3343306418917099455052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224159336315027280876 rfl
  have hBridge5 : (rup q11EdgeS003G022082P07AtanRatio) = N3.frac (12458898169) 1099511627776 := root129_rup_cert (12458898169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P07AtanUp = N3.frac (12458898169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12458898169 : Int) * 1099511627776 = (12458898169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P07AtanRatio) = q11EdgeS003G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P07AtanH0 : Rat := ((925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G022082P07AtanH1 : Rat := ((49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G022082P07AtanH2 : Rat := ((518931380901944054334395388823295532150757399283490308746189250807453 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G022082P07AtanH3 : Rat := ((3924539231205017744062342238048029335506908551 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G022082P07AtanH4 : Rat := ((207762296851076180905655 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P07AtanP1 : Rat := ((2425377243134277441 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G022082P07AtanP2 : Rat := ((5882454771513627948317380757161508481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G022082P07AtanP3 : Rat := ((14267171936595798863734845087311770089263187665528477121 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G022082P07AtanP4 : Rat := ((34603274138903448791460849383669337921402660058377666392949485223434927361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G022082P07AtanP5 : Rat := ((83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G022082P07AtanP6 : Rat := ((203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G022082P07AtanH6_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 6 0 = q11EdgeS003G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P07AtanH5_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 5 1 = q11EdgeS003G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2425377243134277441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH6)) = q11EdgeS003G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 5 0 q11EdgeS003G022082P07AtanH6 q11EdgeS003G022082P07AtanH5 q11EdgeS003G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fd8b4c75126c0a0 : q11EdgeS003G022082P07AtanH4 = N3.frac (207762296851076180905655) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanH4_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 4 2 = q11EdgeS003G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH4 = N3.frac (207762296851076180905655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fd8b4c75126c0a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2425377243134277441 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2425377243134277441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH5) = N3.frac (-2425377243134277441) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2425377243134277441 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207762296851076180905655 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH5)) = N3.frac (207762296851076180905655) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207762296851076180905655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207762296851076180905655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH5)) = q11EdgeS003G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 4 1 q11EdgeS003G022082P07AtanH5 q11EdgeS003G022082P07AtanH4 q11EdgeS003G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0fc1b93bfbd166d6 : q11EdgeS003G022082P07AtanH3 = N3.frac (3924539231205017744062342238048029335506908551) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanH3_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 3 3 = q11EdgeS003G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH3 = N3.frac (3924539231205017744062342238048029335506908551) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0fc1b93bfbd166d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH4 = N3.frac (207762296851076180905655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fd8b4c75126c0a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2425377243134277441 : Int) * (207762296851076180905655 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-55989105195989835420596848297469935092095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH4) = N3.frac (-55989105195989835420596848297469935092095) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-55989105195989835420596848297469935092095 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3924539231205017744062342238048029335506908551 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH4)) = N3.frac (3924539231205017744062342238048029335506908551) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3924539231205017744062342238048029335506908551 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3924539231205017744062342238048029335506908551 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH4)) = q11EdgeS003G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 3 2 q11EdgeS003G022082P07AtanH4 q11EdgeS003G022082P07AtanH3 q11EdgeS003G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d6eac06203b17eb : q11EdgeS003G022082P07AtanH2 = N3.frac (518931380901944054334395388823295532150757399283490308746189250807453) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanH2_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 2 4 = q11EdgeS003G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH2 = N3.frac (518931380901944054334395388823295532150757399283490308746189250807453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9d6eac06203b17eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH3 = N3.frac (3924539231205017744062342238048029335506908551) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0fc1b93bfbd166d6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2425377243134277441 : Int) * (3924539231205017744062342238048029335506908551 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-9518488141152342588930320366471663351526170083142303011049297991 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH3) = N3.frac (-9518488141152342588930320366471663351526170083142303011049297991) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-9518488141152342588930320366471663351526170083142303011049297991 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518931380901944054334395388823295532150757399283490308746189250807453 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH3)) = N3.frac (518931380901944054334395388823295532150757399283490308746189250807453) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518931380901944054334395388823295532150757399283490308746189250807453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518931380901944054334395388823295532150757399283490308746189250807453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH3)) = q11EdgeS003G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 2 3 q11EdgeS003G022082P07AtanH3 q11EdgeS003G022082P07AtanH2 q11EdgeS003G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c96e545c98b64ae : q11EdgeS003G022082P07AtanH1 = N3.frac (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanH1_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 1 5 = q11EdgeS003G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH1 = N3.frac (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4c96e545c98b64ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH2 = N3.frac (518931380901944054334395388823295532150757399283490308746189250807453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9d6eac06203b17eb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2425377243134277441 : Int) * (518931380901944054334395388823295532150757399283490308746189250807453 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-1258604361987820701723907407757345103035413966679978830231653584086354092092210972567773 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH2) = N3.frac (-1258604361987820701723907407757345103035413966679978830231653584086354092092210972567773) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-1258604361987820701723907407757345103035413966679978830231653584086354092092210972567773 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH2)) = N3.frac (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH2)) = q11EdgeS003G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 1 4 q11EdgeS003G022082P07AtanH2 q11EdgeS003G022082P07AtanH1 q11EdgeS003G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a3eeecc64eff9c6 : q11EdgeS003G022082P07AtanH0 = N3.frac (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanH0_exact : hsum (-q11EdgeS003G022082P07AtanDown ^ 2) 0 6 = q11EdgeS003G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge8 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (-2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P07AtanH0 = N3.frac (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0a3eeecc64eff9c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P07AtanH1 = N3.frac (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_4c96e545c98b64ae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2425377243134277441 : Int) * (49012402367462607988729302655127389964991851980686551094441434601837540963279012859620296041 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-39624521777794797678819757270306058829774271975963274003477456927882294332706938449169733484853433515682637027 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH1) = N3.frac (-39624521777794797678819757270306058829774271975963274003477456927882294332706938449169733484853433515682637027) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-39624521777794797678819757270306058829774271975963274003477456927882294332706938449169733484853433515682637027 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH1)) = N3.frac (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P07AtanDown ^ 2)) * q11EdgeS003G022082P07AtanH1)) = q11EdgeS003G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P07AtanDown ^ 2) 0 5 q11EdgeS003G022082P07AtanH1 q11EdgeS003G022082P07AtanH0 q11EdgeS003G022082P07AtanH1_exact hBridge33
theorem q11EdgeS003G022082P07AtanP0_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_338a3b1f6d16d99b : q11EdgeS003G022082P07AtanP1 = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP1_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP1 = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_338a3b1f6d16d99b
  have hBridge2 : q11EdgeS003G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP0 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2425377243134277441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2425377243134277441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP0 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 0 q11EdgeS003G022082P07AtanP0 q11EdgeS003G022082P07AtanP1 q11EdgeS003G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb5be66d65eaca5b : q11EdgeS003G022082P07AtanP2 = N3.frac (5882454771513627948317380757161508481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP2_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP2 = N3.frac (5882454771513627948317380757161508481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cb5be66d65eaca5b
  have hBridge2 : q11EdgeS003G022082P07AtanP1 = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_338a3b1f6d16d99b
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2425377243134277441 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5882454771513627948317380757161508481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP1 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (5882454771513627948317380757161508481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5882454771513627948317380757161508481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5882454771513627948317380757161508481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP1 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 1 q11EdgeS003G022082P07AtanP1 q11EdgeS003G022082P07AtanP2 q11EdgeS003G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d6c8b474e73d8b0 : q11EdgeS003G022082P07AtanP3 = N3.frac (14267171936595798863734845087311770089263187665528477121) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP3_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP3 = N3.frac (14267171936595798863734845087311770089263187665528477121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4d6c8b474e73d8b0
  have hBridge2 : q11EdgeS003G022082P07AtanP2 = N3.frac (5882454771513627948317380757161508481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cb5be66d65eaca5b
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5882454771513627948317380757161508481 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (14267171936595798863734845087311770089263187665528477121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP2 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (14267171936595798863734845087311770089263187665528477121) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14267171936595798863734845087311770089263187665528477121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (14267171936595798863734845087311770089263187665528477121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP2 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 2 q11EdgeS003G022082P07AtanP2 q11EdgeS003G022082P07AtanP3 q11EdgeS003G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9763939c09f395b : q11EdgeS003G022082P07AtanP4 = N3.frac (34603274138903448791460849383669337921402660058377666392949485223434927361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP4_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP4 = N3.frac (34603274138903448791460849383669337921402660058377666392949485223434927361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f9763939c09f395b
  have hBridge2 : q11EdgeS003G022082P07AtanP3 = N3.frac (14267171936595798863734845087311770089263187665528477121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4d6c8b474e73d8b0
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14267171936595798863734845087311770089263187665528477121 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (34603274138903448791460849383669337921402660058377666392949485223434927361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP3 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (34603274138903448791460849383669337921402660058377666392949485223434927361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34603274138903448791460849383669337921402660058377666392949485223434927361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (34603274138903448791460849383669337921402660058377666392949485223434927361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP3 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 3 q11EdgeS003G022082P07AtanP3 q11EdgeS003G022082P07AtanP4 q11EdgeS003G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8d754c81693a43b : q11EdgeS003G022082P07AtanP5 = N3.frac (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP5_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP5 = N3.frac (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d8d754c81693a43b
  have hBridge2 : q11EdgeS003G022082P07AtanP4 = N3.frac (34603274138903448791460849383669337921402660058377666392949485223434927361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f9763939c09f395b
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34603274138903448791460849383669337921402660058377666392949485223434927361 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP4 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP4 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 4 q11EdgeS003G022082P07AtanP4 q11EdgeS003G022082P07AtanP5 q11EdgeS003G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86af08c716d3b796 : q11EdgeS003G022082P07AtanP6 = N3.frac (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanP6_exact : (q11EdgeS003G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P07AtanP6 = N3.frac (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_86af08c716d3b796
  have hBridge2 : q11EdgeS003G022082P07AtanP5 = N3.frac (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d8d754c81693a43b
  have hBridge3 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1557362271 : Int) * (1557362271 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2425377243134277441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P07AtanDown ^ 2) = (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanDown) := pow_two q11EdgeS003G022082P07AtanDown
  have hBridge10 : (q11EdgeS003G022082P07AtanDown ^ 2) = N3.frac (2425377243134277441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83925993634433284774618430470394093538372480231504451892137440764280800430797600999055963201 : Int) * (2425377243134277441 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P07AtanP5 * (q11EdgeS003G022082P07AtanDown ^ 2)) = N3.frac (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P07AtanP5 * (q11EdgeS003G022082P07AtanDown ^ 2)) = q11EdgeS003G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P07AtanDown ^ 2) 5 q11EdgeS003G022082P07AtanP5 q11EdgeS003G022082P07AtanP6 q11EdgeS003G022082P07AtanP5_exact hBridge19
def q11EdgeS003G022082P07AtanSeries : QI := ⟨((354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081 : Rat) / (5005 * 2 ^ 481)), ((354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G022082P07AtanShifted : QI := ⟨((763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497 : Rat) / (477313995361328125 * 2 ^ 481)), ((763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G022082P07AtanPositive : QI := ⟨((3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Rat) / (477313995361328125 * 2 ^ 481)), ((3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G022082P07AtanValue : QI := ⟨((1445293572537 : Rat) / 1099511627776), ((1445293572539 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e9922c76b435b157 : q11EdgeS003G022082P07AtanSeries.lo = N3.frac (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d4b53eb76595404 : q11EdgeS003G022082P07AtanSeries.hi = N3.frac (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanSeries_exact : atser q11EdgeS003G022082P07AtanRatio = q11EdgeS003G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P07AtanRatio q11EdgeS003G022082P07AtanDown q11EdgeS003G022082P07AtanUp q11EdgeS003G022082P07AtanH0 q11EdgeS003G022082P07AtanP6 q11EdgeS003G022082P07AtanSeries
    q11EdgeS003G022082P07AtanDown_exact q11EdgeS003G022082P07AtanUp_exact q11EdgeS003G022082P07AtanH0_exact q11EdgeS003G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07AtanDown = N3.frac (1557362271) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G022082P07AtanUp = N3.frac (12458898169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P07AtanH0 = N3.frac (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0a3eeecc64eff9c6
  have hBridge7 : q11EdgeS003G022082P07AtanP6 = N3.frac (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_86af08c716d3b796
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1557362271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1557362271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G022082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1557362271 : Int) * (925849803310978216965470010720957923613759313809640062553638915159930203766850525812679523389726360049794362301213 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (1441883552289288355204875104478785379214568731801982709511117160227445230339835089397178703141421862155711421156413863734723 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) = N3.frac (1441883552289288355204875104478785379214568731801982709511117160227445230339835089397178703141421862155711421156413863734723) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1557362271 : Int) * (203552195068386717752711916236031644304582905952805561222687944838131004192797807889383597082243112997420448641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) = N3.frac (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat)) = N3.frac (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1441883552289288355204875104478785379214568731801982709511117160227445230339835089397178703141421862155711421156413863734723 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) - ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat))) = N3.frac (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1441883552289288355204875104478785379214568731801982709511117160227445230339835089397178703141421862155711421156413863734723 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (317004508778737739065599446278108013602049450122440687647194834497434428085206115938432155542151108231772327037386623711 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (354073333095661754962804588345896030000468630409317057828634613705963275330212134863757351861428159932866684078160753750147997717946392209349171551 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) + ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat))) = N3.frac (354073333095661754962804588345896030000468630409317057828634613705963275330212134863757351861428159932866684078160753750147997717946392209349171551) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12458898169 : Int) * 137438953472 - (1557362271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G022082P07AtanUp - q11EdgeS003G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((354073333095661754962804588345896030000468630409317057828634613705963275330212134863757351861428159932866684078160753750147997717946392209349171551 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) + ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P07AtanUp - q11EdgeS003G022082P07AtanDown)) = N3.frac (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G022082P07AtanSeries.lo = N3.frac (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9922c76b435b157
  have hBridge52 : q11EdgeS003G022082P07AtanSeries.hi = N3.frac (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d4b53eb76595404
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) - ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat))) = q11EdgeS003G022082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanH0) + ((q11EdgeS003G022082P07AtanDown * q11EdgeS003G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P07AtanUp - q11EdgeS003G022082P07AtanDown)) = q11EdgeS003G022082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e8f047eae616ffc : q11EdgeS003G022082P07AtanShifted.lo = N3.frac (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11d37aff37ae1421 : q11EdgeS003G022082P07AtanShifted.hi = N3.frac (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanShifted_exact : atanS q11EdgeS003G022082P07AtanReduced = q11EdgeS003G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P07AtanReduced q11EdgeS003G022082P07AtanRatio q11EdgeS003G022082P07AtanIndex q11EdgeS003G022082P07AtanSeries q11EdgeS003G022082P07AtanShifted
    q11EdgeS003G022082P07AtanIndex_exact q11EdgeS003G022082P07AtanRatio_exact q11EdgeS003G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P07AtanSeries.lo = N3.frac (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e9922c76b435b157
  have hBridge9 : q11EdgeS003G022082P07AtanSeries.hi = N3.frac (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2d4b53eb76595404
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (354073333095661754962804344252424270372409549897743423685464140127886681050882646523734788836918534324157411485400986293794659253254573421648914081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P07AtanSeries.lo) = N3.frac (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (354073333124082284768269529652141074207339432709629362596134823797438731946611350777878887847737427189291579747157757036393015066050616280843049311 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P07AtanSeries.hi) = N3.frac (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P07AtanShifted.lo = N3.frac (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e8f047eae616ffc
  have hBridge21 : q11EdgeS003G022082P07AtanShifted.hi = N3.frac (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11d37aff37ae1421
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P07AtanSeries.lo) = q11EdgeS003G022082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P07AtanSeries.hi) = q11EdgeS003G022082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c5e0ebe5967e1ef : q11EdgeS003G022082P07AtanPositive.lo = N3.frac (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e29f5efe8b7ca8e1 : q11EdgeS003G022082P07AtanPositive.hi = N3.frac (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P07AtanPositive_exact : atanP q11EdgeS003G022082P07AtanMagnitude = q11EdgeS003G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P07AtanMagnitude q11EdgeS003G022082P07AtanReduced q11EdgeS003G022082P07AtanShifted q11EdgeS003G022082P07AtanPositive
    q11EdgeS003G022082P07AtanReduced_exact q11EdgeS003G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07AtanMagnitude = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (205578969181250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205578969181249999999 rfl
  have hInt7 : (1 : Int) * 205578969181250000000 < (784431862433962363763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578852893252712363762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P07AtanShifted.lo = N3.frac (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8e8f047eae616ffc
  have hBridge24 : q11EdgeS003G022082P07AtanShifted.hi = N3.frac (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11d37aff37ae1421
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (763830071996231899464195556021926882177955702851182425549322576034888029656248472077432360828594361790763079597759297347446402869904646086264152610317409213777199 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P07AtanShifted.hi) = N3.frac (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (763830071993521506524822292531532006812966473710677099435454089774883530856359000395280180994038678599469106014052643751978063810661767797083301274496319328844497 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P07AtanShifted.lo) = N3.frac (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P07AtanPositive.lo = N3.frac (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c5e0ebe5967e1ef
  have hBridge46 : q11EdgeS003G022082P07AtanPositive.hi = N3.frac (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e29f5efe8b7ca8e1
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P07AtanShifted.hi) = q11EdgeS003G022082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P07AtanShifted.lo) = q11EdgeS003G022082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P07AtanValue_exact : atanI q11EdgeS003G022082P07AtanArgument = q11EdgeS003G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P07AtanArgument q11EdgeS003G022082P07AtanMagnitude q11EdgeS003G022082P07AtanPositive q11EdgeS003G022082P07AtanValue
    q11EdgeS003G022082P07AtanMagnitude_exact q11EdgeS003G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07AtanArgument = N3.frac (784431862433962363763) (205578969181250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (205578969181250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205578969181249999999 rfl
  have hInt7 : (0 : Int) * 205578969181250000000 ≤ (784431862433962363763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784431862433962363763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P07AtanPositive.lo = N3.frac (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2c5e0ebe5967e1ef
  have hBridge10 : q11EdgeS003G022082P07AtanPositive.hi = N3.frac (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e29f5efe8b7ca8e1
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1445293572537 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2805395926612908392663194714217961560800688434222348150803588154450432834775609289147827880100770994927582511817424178503929852910958005520057126325380391481901056 rfl
  have hInt13 : (3917313485714098833773949982407865504735333350794919507255147566602642040893973417228342950802177701032042397478456664499177884642330412679387252521099225419971281 : Int) * 1099511627776 < ((1445293572537 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174712619516612236850525633208414278484539094166281878884308685249309587860981082690194742166528145173837659970341352576643633088118431086918873674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P07AtanPositive.lo) = N3.frac (1445293572537) 1099511627776 := root129_rdn_cert (1445293572537 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1445293572539 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2805395949549581977247085179775549607122059193335271217687867426664075207587968705154203004395637953677759533005002997581012128185701839823348075450053384300658687 rfl
  have hInt17 : (3917313485716809226728223788628907983247891181672556712565442190504589689842302373108993842749916336082526484173499813795153324560512118623970971286915697487938863 : Int) * 1099511627776 ≤ (1445293572539 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174712596579938652266635167650826232163168335053358812000029413035667215048621666683819617871661186423660638782762533499561357813374596783627924549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G022082P07AtanPositive.hi) = N3.frac (1445293572539) 1099511627776 := root129_rup_cert (1445293572539 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P07AtanValue.lo = N3.frac (1445293572537) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P07AtanValue.hi = N3.frac (1445293572539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1445293572537 : Int) * 1099511627776 = (1445293572537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P07AtanPositive.lo) = q11EdgeS003G022082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1445293572539 : Int) * 1099511627776 = (1445293572539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P07AtanPositive.hi) = q11EdgeS003G022082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P07 : EV := ⟨⟨((-561804235307 : Rat) / 1099511627776), ((-70225529413 : Rat) / 137438953472)⟩, ⟨((527765731911 : Rat) / 2199023255552), ((263882865957 : Rat) / 1099511627776)⟩, ⟨((1445293572537 : Rat) / 1099511627776), ((1445293572539 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P07AtU_exact : edge q11EdgeS003G022082P07U q11EdgeS003G022082Y = q11EdgeS003G022082P07 := by
  refine q11Edge082_exact q11EdgeS003G022082P07U q11EdgeS003G022082Y q11EdgeS003G022082P07LogArgument q11EdgeS003G022082P07AtanArgument q11EdgeS003G022082P07LogValue q11EdgeS003G022082P07AtanValue q11EdgeS003G022082P07
    q11EdgeS003G022082P07LogArgument_exact q11EdgeS003G022082P07AtanArgument_exact q11EdgeS003G022082P07LogValue_exact q11EdgeS003G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P07U = N3.frac (784431862433962363763) (637894555807745950625) := rfl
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
  have hInt17 : 0 < (637894555807745950625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637894555807745950624 rfl
  have hInt18 : (0 : Int) * 637894555807745950625 ≤ (784431862433962363763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784431862433962363763 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P07LogValue.lo = N3.frac (527765731911) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082P07LogValue.hi = N3.frac (263882865957) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (527765731911 : Int) * (2199023255552 : Int) = (527765731911 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) = N3.frac (527765731911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (263882865957 : Int) * (1099511627776 : Int) = (263882865957 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) = N3.frac (263882865957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P07AtanValue.lo = N3.frac (1445293572537) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P07AtanValue.hi = N3.frac (1445293572539) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((527765731911 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1671257523641 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1671257523641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (784431862433962363763 : Int) * (-1671257523641 : Int) * (1402744962811246449362332549120000 : Int) = (-1310987651876481514957946214221083 : Int) * 637894555807745950625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1310987651876481514957946214221083) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1445293572537 : Int) * (8767156017570290308514578432 : Int) = (3714024535080532929691640625 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.lo) = N3.frac (3714024535080532929691640625) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1310987651876481514957946214221083 : Int) * 8767156017570290308514578432 + (3714024535080532929691640625 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (-716743726263596246207283714221083 : Int) * 1402744962811246449362332549120000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.lo)) = N3.frac (-716743726263596246207283714221083) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((263882865957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-835628761819 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-835628761819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (637894555807745950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (701372481405623224681166274560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (784431862433962363763 : Int) * (-835628761819 : Int) * (701372481405623224681166274560000 : Int) = (-655493825937064109685322163564897 : Int) * 637894555807745950625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (-655493825937064109685322163564897) (701372481405623224681166274560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1445293572539 : Int) * (8767156017570290308514578432 : Int) = (3714024535085672403921171875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.hi) = N3.frac (3714024535085672403921171875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (701372481405623224681166274560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (701372481405623224681166274560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-655493825937064109685322163564897 : Int) * 8767156017570290308514578432 + (3714024535085672403921171875 : Int) * 701372481405623224681166274560000) * (701372481405623224681166274560000 : Int) = (-358371863130210317371628413564897 : Int) * 701372481405623224681166274560000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.hi)) = N3.frac (-358371863130210317371628413564897) (701372481405623224681166274560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-561804235307 : Int) * 1402744962811246449362332549120000 ≤ (-716743726263596246207283714221083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595993344510352597519446512238592 rfl
  have hInt80 : (-716743726263596246207283714221083 : Int) * 1099511627776 < ((-561804235307 : Int)+1) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806751618300893851842886036881407 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.lo))) = N3.frac (-561804235307) 1099511627776 := root129_rdn_cert (-561804235307 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (701372481405623224681166274560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-561804235304 : Int)-1) * 701372481405623224681166274560000 < (-358371863130210317371628413564897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641062574442094396184055857020927 rfl
  have hInt84 : (-358371863130210317371628413564897 : Int) * 1099511627776 ≤ (-561804235304 : Int) * 701372481405623224681166274560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60309906963528828497110417539072 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.hi))) = N3.frac (-561804235304) 1099511627776 := root129_rup_cert (-561804235304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P07.g.lo = N3.frac (-561804235307) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-561804235307 : Int) * 1099511627776 = (-561804235307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.lo))) = q11EdgeS003G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P07.g.hi = N3.frac (-70225529413) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-561804235304 : Int) * 137438953472 = (-70225529413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P07AtanValue.hi))) = q11EdgeS003G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P07.l.lo = N3.frac (527765731911) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (527765731911 : Int) * 2199023255552 = (527765731911 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.lo) = q11EdgeS003G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P07.l.hi = N3.frac (263882865957) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (263882865957 : Int) * 1099511627776 = (263882865957 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P07LogValue.hi) = q11EdgeS003G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P07.a.lo = N3.frac (1445293572537) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1445293572537 : Int) * 1099511627776 = (1445293572537 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P07AtanValue.lo = q11EdgeS003G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P07.a.hi = N3.frac (1445293572539) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1445293572539 : Int) * 1099511627776 = (1445293572539 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P07AtanValue.hi = q11EdgeS003G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P07_exact : edge (q11EdgeS003G022082X - pinnedEdge 7) q11EdgeS003G022082Y = q11EdgeS003G022082P07 := by
  rw [q11EdgeS003G022082P07U_exact]
  exact q11EdgeS003G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
