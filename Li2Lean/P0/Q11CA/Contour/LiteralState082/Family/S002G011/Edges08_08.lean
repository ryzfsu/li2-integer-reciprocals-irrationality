/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P08U : Rat := ((89803207600697321311 : Rat) / 78511046564278445000)
def q11EdgeS002G011082P08LogArgument : Rat := ((8222777563165550002200823084210774758721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082P08AtanArgument : Rat := ((12829029657242474473 : Rat) / 1796603756250000000)
theorem q11EdgeS002G011082P08U_exact : q11EdgeS002G011082X - pinnedEdge 8 = q11EdgeS002G011082P08U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (40 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (89803207600697321311 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 8) = N3.frac (89803207600697321311) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P08U = N3.frac (89803207600697321311) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89803207600697321311 : Int) * 78511046564278445000 = (89803207600697321311 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 8) = q11EdgeS002G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P08LogArgument_exact : q11EdgeS002G011082P08U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P08LogArgument := by
  have hBridge1 : q11EdgeS002G011082P08U = N3.frac (89803207600697321311) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89803207600697321311 : Int) * (89803207600697321311 : Int) * (6163984432618298222817103491618025000000 : Int) = (8064616095373941140911760584210774758721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082P08U * q11EdgeS002G011082P08U) = N3.frac (8064616095373941140911760584210774758721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08U ^ 2) = (q11EdgeS002G011082P08U * q11EdgeS002G011082P08U) := pow_two q11EdgeS002G011082P08U
  have hBridge8 : (q11EdgeS002G011082P08U ^ 2) = N3.frac (8064616095373941140911760584210774758721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8064616095373941140911760584210774758721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P08U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P08LogArgument = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 = (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P08U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P08AtanArgument_exact : q11EdgeS002G011082P08U / q11EdgeS002G011082Y = q11EdgeS002G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P08U = N3.frac (89803207600697321311) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89803207600697321311 : Int) * 15702209312855689 * (1796603756250000000 : Int) = (12829029657242474473 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P08U / q11EdgeS002G011082Y) = N3.frac (12829029657242474473) (1796603756250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P08AtanArgument = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hInt10 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12829029657242474473 : Int) * 1796603756250000000 = (12829029657242474473 : Int) * 1796603756250000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P08U / q11EdgeS002G011082Y) = q11EdgeS002G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P08LogK : Int := 1
def q11EdgeS002G011082P08LogDown : Rat := ((733376247307 : Rat) / 1099511627776)
def q11EdgeS002G011082P08LogUp : Rat := ((183344061827 : Rat) / 274877906944)
def q11EdgeS002G011082P08LogY : Rat := ((-366135380469 : Rat) / 1832887875083)
theorem q11EdgeS002G011082P08LogK_exact : logRed q11EdgeS002G011082P08LogArgument = q11EdgeS002G011082P08LogK := by
  have hBridge1 : q11EdgeS002G011082P08LogArgument = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1417078571337874391362452491490078208319 : Int) * 8222777563165550002200823084210774758721 + (1890387947766144242830316939927512510128 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P08LogArgument.num = (8222777563165550002200823084210774758721 : Int) ∧ q11EdgeS002G011082P08LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (-1417078571337874391362452491490078208319) (1890387947766144242830316939927512510128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8222777563165550002200823084210774758721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8222777563165550002200823084210774758721 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8222777563165550002200823084210774758721 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8222777563165550002200823084210774758721 : Int) * 1 * (6163984432618298222817103491618025000000 : Int) = (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P08LogArgument / pow2z (0 : Int)) = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt41 : (4 : Int) * 6163984432618298222817103491618025000000 < (8222777563165550002200823084210774758721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12394959023457115334055286160224276162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8222777563165550002200823084210774758721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G011082P08LogDown_exact : rdn (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK) = q11EdgeS002G011082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogArgument = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12327968865236596445634206983236050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8222777563165550002200823084210774758721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK) = N3.frac (8222777563165550002200823084210774758721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12327968865236596445634206983236050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733376247307 : Int) * 12327968865236596445634206983236050000000 ≤ (8222777563165550002200823084210774758721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11374232305758010771037871281603011834496 rfl
  have hInt18 : (8222777563165550002200823084210774758721 : Int) * 1099511627776 < ((733376247307 : Int)+1) * 12327968865236596445634206983236050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953736559478585674596335701633038165503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK)) = N3.frac (733376247307) 1099511627776 := root129_rdn_cert (733376247307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P08LogDown = N3.frac (733376247307) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733376247307 : Int) * 1099511627776 = (733376247307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK)) = q11EdgeS002G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P08LogUp_exact : rup (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK) = q11EdgeS002G011082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogArgument = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12327968865236596445634206983236050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8222777563165550002200823084210774758721 : Int) * 1 * (12327968865236596445634206983236050000000 : Int) = (8222777563165550002200823084210774758721 : Int) * 6163984432618298222817103491618025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK) = N3.frac (8222777563165550002200823084210774758721) (12327968865236596445634206983236050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12327968865236596445634206983236050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733376247308 : Int)-1) * 12327968865236596445634206983236050000000 < (8222777563165550002200823084210774758721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11374232305758010771037871281603011834495 rfl
  have hInt18 : (8222777563165550002200823084210774758721 : Int) * 1099511627776 ≤ (733376247308 : Int) * 12327968865236596445634206983236050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953736559478585674596335701633038165504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK)) = N3.frac (733376247308) 1099511627776 := root129_rup_cert (733376247308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P08LogUp = N3.frac (183344061827) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733376247308 : Int) * 274877906944 = (183344061827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P08LogArgument / pow2z q11EdgeS002G011082P08LogK)) = q11EdgeS002G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P08LogY_exact : logCoordinate q11EdgeS002G011082P08LogDown = q11EdgeS002G011082P08LogY := by
  have hBridge1 : q11EdgeS002G011082P08LogDown = N3.frac (733376247307) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733376247307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366135380469 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P08LogDown - (1 : Rat)) = N3.frac (-366135380469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733376247307 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1832887875083 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P08LogDown + (1 : Rat)) = N3.frac (1832887875083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366135380469 : Int) * 1099511627776 * (1832887875083 : Int) = (-366135380469 : Int) * 1099511627776 * (1832887875083 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P08LogDown - (1 : Rat)) / (q11EdgeS002G011082P08LogDown + (1 : Rat))) = N3.frac (-366135380469) (1832887875083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P08LogDown = ((q11EdgeS002G011082P08LogDown - (1 : Rat)) / (q11EdgeS002G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P08LogDown = N3.frac (-366135380469) (1832887875083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt23 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366135380469 : Int) * 1832887875083 = (-366135380469 : Int) * 1832887875083 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P08LogDown = q11EdgeS002G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P08LogH0 : Rat := ((166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908 : Rat) / 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865)
def q11EdgeS002G011082P08LogH1 : Rat := ((50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689 : Rat) / 147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355)
def q11EdgeS002G011082P08LogH2 : Rat := ((3005363731405738178531962466319698543141249968940415943183445902154062107488 : Rat) / 14597420517482322964980029472311347398274006493916666255230858114103792497065)
def q11EdgeS002G011082P08LogH3 : Rat := ((128125848441018491115985790859867547690335930030215 : Rat) / 869029097965612248899758935745010789972962252790717)
def q11EdgeS002G011082P08LogH4 : Rat := ((38160753640369639614765428 : Rat) / 332588318300001226213432011)
def q11EdgeS002G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P08LogP1 : Rat := ((134055116831179386659961 : Rat) / 3359477962626275012256889)
def q11EdgeS002G011082P08LogP2 : Rat := ((17970774348621154881879021629380953963440521521 : Rat) / 11286092181371587648048817347337802467181327958321)
def q11EdgeS002G011082P08LogP3 : Rat := ((2409074254851170558635750213714646512949020740572794320010736129520681 : Rat) / 37915377967486553155792284343665837398114302581601730533067163932737123369)
def q11EdgeS002G011082P08LogP4 : Rat := ((322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441 : Rat) / 127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041)
def q11EdgeS002G011082P08LogP5 : Rat := ((43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801 : Rat) / 427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449)
def q11EdgeS002G011082P08LogP6 : Rat := ((5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761 : Rat) / 1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161)
theorem q11EdgeS002G011082P08LogH6_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 6 0 = q11EdgeS002G011082P08LogH6 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P08LogH5_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 5 1 = q11EdgeS002G011082P08LogH5 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359477962626275012256889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH6)) = q11EdgeS002G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 5 0 q11EdgeS002G011082P08LogH6 q11EdgeS002G011082P08LogH5 q11EdgeS002G011082P08LogH6_exact hBridge32
theorem q11EdgeS002G011082P08LogH4_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 4 2 = q11EdgeS002G011082P08LogH4 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH4 = N3.frac (38160753640369639614765428) (332588318300001226213432011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36954257588889025134825779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (1 : Int) * (36954257588889025134825779 : Int) = (134055116831179386659961 : Int) * 3359477962626275012256889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH5) = N3.frac (134055116831179386659961) (36954257588889025134825779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36954257588889025134825779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332588318300001226213432011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36954257588889025134825779 + (134055116831179386659961 : Int) * 9) * (332588318300001226213432011 : Int) = (38160753640369639614765428 : Int) * 9 * 36954257588889025134825779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH5)) = N3.frac (38160753640369639614765428) (332588318300001226213432011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332588318300001226213432011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332588318300001226213432011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38160753640369639614765428 : Int) * 332588318300001226213432011 = (38160753640369639614765428 : Int) * 332588318300001226213432011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH5)) = q11EdgeS002G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 4 1 q11EdgeS002G011082P08LogH5 q11EdgeS002G011082P08LogH4 q11EdgeS002G011082P08LogH5_exact hBridge32
theorem q11EdgeS002G011082P08LogH3_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 3 3 = q11EdgeS002G011082P08LogH3 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH3 = N3.frac (128125848441018491115985790859867547690335930030215) (869029097965612248899758935745010789972962252790717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH4 = N3.frac (38160753640369639614765428) (332588318300001226213432011) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332588318300001226213432011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124147013995087464128536990820715827138994607541531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (38160753640369639614765428 : Int) * (124147013995087464128536990820715827138994607541531 : Int) = (568404920847289569635542862735960078763046069812 : Int) * 3359477962626275012256889 * 332588318300001226213432011 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH4) = N3.frac (568404920847289569635542862735960078763046069812) (124147013995087464128536990820715827138994607541531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124147013995087464128536990820715827138994607541531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (869029097965612248899758935745010789972962252790717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124147013995087464128536990820715827138994607541531 + (568404920847289569635542862735960078763046069812 : Int) * 7) * (869029097965612248899758935745010789972962252790717 : Int) = (128125848441018491115985790859867547690335930030215 : Int) * 7 * 124147013995087464128536990820715827138994607541531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH4)) = N3.frac (128125848441018491115985790859867547690335930030215) (869029097965612248899758935745010789972962252790717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (869029097965612248899758935745010789972962252790717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (869029097965612248899758935745010789972962252790717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128125848441018491115985790859867547690335930030215 : Int) * 869029097965612248899758935745010789972962252790717 = (128125848441018491115985790859867547690335930030215 : Int) * 869029097965612248899758935745010789972962252790717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH4)) = q11EdgeS002G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 3 2 q11EdgeS002G011082P08LogH4 q11EdgeS002G011082P08LogH3 q11EdgeS002G011082P08LogH4_exact hBridge32
theorem q11EdgeS002G011082P08LogH2_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 2 4 = q11EdgeS002G011082P08LogH2 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH2 = N3.frac (3005363731405738178531962466319698543141249968940415943183445902154062107488) (14597420517482322964980029472311347398274006493916666255230858114103792497065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH3 = N3.frac (128125848441018491115985790859867547690335930030215) (869029097965612248899758935745010789972962252790717) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (869029097965612248899758935745010789972962252790717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2919484103496464592996005894462269479654801298783333251046171622820758499413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (128125848441018491115985790859867547690335930030215 : Int) * (2919484103496464592996005894462269479654801298783333251046171622820758499413 : Int) = (17175925581854717107191314371485812697289734031416538427454855866660721615 : Int) * 3359477962626275012256889 * 869029097965612248899758935745010789972962252790717 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH3) = N3.frac (17175925581854717107191314371485812697289734031416538427454855866660721615) (2919484103496464592996005894462269479654801298783333251046171622820758499413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2919484103496464592996005894462269479654801298783333251046171622820758499413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14597420517482322964980029472311347398274006493916666255230858114103792497065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2919484103496464592996005894462269479654801298783333251046171622820758499413 + (17175925581854717107191314371485812697289734031416538427454855866660721615 : Int) * 5) * (14597420517482322964980029472311347398274006493916666255230858114103792497065 : Int) = (3005363731405738178531962466319698543141249968940415943183445902154062107488 : Int) * 5 * 2919484103496464592996005894462269479654801298783333251046171622820758499413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH3)) = N3.frac (3005363731405738178531962466319698543141249968940415943183445902154062107488) (14597420517482322964980029472311347398274006493916666255230858114103792497065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14597420517482322964980029472311347398274006493916666255230858114103792497065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14597420517482322964980029472311347398274006493916666255230858114103792497065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3005363731405738178531962466319698543141249968940415943183445902154062107488 : Int) * 14597420517482322964980029472311347398274006493916666255230858114103792497065 = (3005363731405738178531962466319698543141249968940415943183445902154062107488 : Int) * 14597420517482322964980029472311347398274006493916666255230858114103792497065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH3)) = q11EdgeS002G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 2 3 q11EdgeS002G011082P08LogH3 q11EdgeS002G011082P08LogH2 q11EdgeS002G011082P08LogH3_exact hBridge32
theorem q11EdgeS002G011082P08LogH1_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 1 5 = q11EdgeS002G011082P08LogH1 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH1 = N3.frac (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689) (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH2 = N3.frac (3005363731405738178531962466319698543141249968940415943183445902154062107488) (14597420517482322964980029472311347398274006493916666255230858114103792497065) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14597420517482322964980029472311347398274006493916666255230858114103792497065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (3005363731405738178531962466319698543141249968940415943183445902154062107488 : Int) * (49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785 : Int) = (402884386133785457548644167781350599458616464999357087038162714684700742286427869547238824887887968 : Int) * 3359477962626275012256889 * 14597420517482322964980029472311347398274006493916666255230858114103792497065 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH2) = N3.frac (402884386133785457548644167781350599458616464999357087038162714684700742286427869547238824887887968) (49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785 + (402884386133785457548644167781350599458616464999357087038162714684700742286427869547238824887887968 : Int) * 3) * (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 : Int) = (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689 : Int) * 3 * 49039712539670499438922111566336720788710459204460739267018084396891031480331467106948901990558530785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH2)) = N3.frac (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689) (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689 : Int) * 147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 = (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689 : Int) * 147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH2)) = q11EdgeS002G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 1 4 q11EdgeS002G011082P08LogH2 q11EdgeS002G011082P08LogH1 q11EdgeS002G011082P08LogH2_exact hBridge32
theorem q11EdgeS002G011082P08LogH0_exact : hsum (q11EdgeS002G011082P08LogY ^ 2) 0 6 = q11EdgeS002G011082P08LogH0 := by
  have hBridge1 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt2 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge6 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge8 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P08LogH0 = N3.frac (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908) (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P08LogH1 = N3.frac (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689) (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355) := rfl
  have hInt19 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134055116831179386659961 : Int) * (50248365698071855811568044069680772587086308599458810528132572540945133707190750715590618465222194689 : Int) * (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) = (2245350178076949796247938820486342217482646302840956750207198217341939358297700974143662239354029730368008404033995261049043 : Int) * 3359477962626275012256889 * 147119137619011498316766334699010162366131377613382217801054253190673094440994401320846705971675592355 := rfl
  have hBridge23 : ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH1) = N3.frac (2245350178076949796247938820486342217482646302840956750207198217341939358297700974143662239354029730368008404033995261049043) (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 + (2245350178076949796247938820486342217482646302840956750207198217341939358297700974143662239354029730368008404033995261049043 : Int) * 1) * (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) = (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908 : Int) * 1 * 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH1)) = N3.frac (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908) (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908 : Int) * 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 = (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908 : Int) * 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P08LogY ^ 2) * q11EdgeS002G011082P08LogH1)) = q11EdgeS002G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 0 5 q11EdgeS002G011082P08LogH1 q11EdgeS002G011082P08LogH0 q11EdgeS002G011082P08LogH1_exact hBridge32
theorem q11EdgeS002G011082P08LogP0_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P08LogP0 := by
  have hBridge1 : q11EdgeS002G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P08LogP1_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P08LogP1 := by
  have hBridge1 : q11EdgeS002G011082P08LogP1 = N3.frac (134055116831179386659961) (3359477962626275012256889) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134055116831179386659961 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP0 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134055116831179386659961 : Int) * 3359477962626275012256889 = (134055116831179386659961 : Int) * 3359477962626275012256889 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP0 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 0 q11EdgeS002G011082P08LogP0 q11EdgeS002G011082P08LogP1 q11EdgeS002G011082P08LogP0_exact hBridge19
theorem q11EdgeS002G011082P08LogP2_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P08LogP2 := by
  have hBridge1 : q11EdgeS002G011082P08LogP2 = N3.frac (17970774348621154881879021629380953963440521521) (11286092181371587648048817347337802467181327958321) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP1 = N3.frac (134055116831179386659961) (3359477962626275012256889) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11286092181371587648048817347337802467181327958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134055116831179386659961 : Int) * (134055116831179386659961 : Int) * (11286092181371587648048817347337802467181327958321 : Int) = (17970774348621154881879021629380953963440521521 : Int) * 3359477962626275012256889 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP1 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (17970774348621154881879021629380953963440521521) (11286092181371587648048817347337802467181327958321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11286092181371587648048817347337802467181327958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11286092181371587648048817347337802467181327958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17970774348621154881879021629380953963440521521 : Int) * 11286092181371587648048817347337802467181327958321 = (17970774348621154881879021629380953963440521521 : Int) * 11286092181371587648048817347337802467181327958321 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP1 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 1 q11EdgeS002G011082P08LogP1 q11EdgeS002G011082P08LogP2 q11EdgeS002G011082P08LogP1_exact hBridge19
theorem q11EdgeS002G011082P08LogP3_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P08LogP3 := by
  have hBridge1 : q11EdgeS002G011082P08LogP3 = N3.frac (2409074254851170558635750213714646512949020740572794320010736129520681) (37915377967486553155792284343665837398114302581601730533067163932737123369) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP2 = N3.frac (17970774348621154881879021629380953963440521521) (11286092181371587648048817347337802467181327958321) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (11286092181371587648048817347337802467181327958321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37915377967486553155792284343665837398114302581601730533067163932737123369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17970774348621154881879021629380953963440521521 : Int) * (134055116831179386659961 : Int) * (37915377967486553155792284343665837398114302581601730533067163932737123369 : Int) = (2409074254851170558635750213714646512949020740572794320010736129520681 : Int) * 11286092181371587648048817347337802467181327958321 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP2 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (2409074254851170558635750213714646512949020740572794320010736129520681) (37915377967486553155792284343665837398114302581601730533067163932737123369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37915377967486553155792284343665837398114302581601730533067163932737123369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37915377967486553155792284343665837398114302581601730533067163932737123369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2409074254851170558635750213714646512949020740572794320010736129520681 : Int) * 37915377967486553155792284343665837398114302581601730533067163932737123369 = (2409074254851170558635750213714646512949020740572794320010736129520681 : Int) * 37915377967486553155792284343665837398114302581601730533067163932737123369 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP2 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 2 q11EdgeS002G011082P08LogP2 q11EdgeS002G011082P08LogP3 q11EdgeS002G011082P08LogP2_exact hBridge19
theorem q11EdgeS002G011082P08LogP4_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P08LogP4 := by
  have hBridge1 : q11EdgeS002G011082P08LogP4 = N3.frac (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441) (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP3 = N3.frac (2409074254851170558635750213714646512949020740572794320010736129520681) (37915377967486553155792284343665837398114302581601730533067163932737123369) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (37915377967486553155792284343665837398114302581601730533067163932737123369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2409074254851170558635750213714646512949020740572794320010736129520681 : Int) * (134055116831179386659961 : Int) * (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 : Int) = (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441 : Int) * 37915377967486553155792284343665837398114302581601730533067163932737123369 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP3 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441) (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441 : Int) * 127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 = (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441 : Int) * 127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP3 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 3 q11EdgeS002G011082P08LogP3 q11EdgeS002G011082P08LogP4 q11EdgeS002G011082P08LogP3_exact hBridge19
theorem q11EdgeS002G011082P08LogP5_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P08LogP5 := by
  have hBridge1 : q11EdgeS002G011082P08LogP5 = N3.frac (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801) (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP4 = N3.frac (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441) (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322948730689060093539198817260514962524893492097231784796089501268258997625617534656464153441 : Int) * (134055116831179386659961 : Int) * (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 : Int) = (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801 : Int) * 127375876726416881659537952120355118931715478453144777316930089342574107741120693784282862313139041 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP4 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801) (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801 : Int) * 427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 = (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801 : Int) * 427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP4 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 4 q11EdgeS002G011082P08LogP4 q11EdgeS002G011082P08LogP5 q11EdgeS002G011082P08LogP4_exact hBridge19
theorem q11EdgeS002G011082P08LogP6_exact : (q11EdgeS002G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P08LogP6 := by
  have hBridge1 : q11EdgeS002G011082P08LogP6 = N3.frac (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761) (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161) := rfl
  have hBridge2 : q11EdgeS002G011082P08LogP5 = N3.frac (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801) (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449) := rfl
  have hBridge3 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hInt4 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge8 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge10 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge9.trans hBridge8
  have hInt11 : (427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43292929823003038667114040714217763775754469204060187849391015563377599835755641461944038897968823933514906395075801 : Int) * (134055116831179386659961 : Int) * (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 : Int) = (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761 : Int) * 427916450832598545918048452125646410856255005253093173587702569037316411514459097108032833271979780193420582876703467103449 * 3359477962626275012256889 := rfl
  have hBridge15 : (q11EdgeS002G011082P08LogP5 * (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761) (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761 : Int) * 1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 = (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761 : Int) * 1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 := rfl
  have hBridge19 : (q11EdgeS002G011082P08LogP5 * (q11EdgeS002G011082P08LogY ^ 2)) = q11EdgeS002G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08LogY ^ 2) 5 q11EdgeS002G011082P08LogP5 q11EdgeS002G011082P08LogP6 q11EdgeS002G011082P08LogP5_exact hBridge19
def q11EdgeS002G011082P08LogPositive : QI := ⟨((316862386351 : Rat) / 1099511627776), ((9901949689 : Rat) / 34359738368)⟩
theorem q11EdgeS002G011082P08LogPositive_exact : logPos q11EdgeS002G011082P08LogArgument q11EdgeS002G011082P08LogK = q11EdgeS002G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P08LogArgument q11EdgeS002G011082P08LogK q11EdgeS002G011082P08LogDown q11EdgeS002G011082P08LogUp q11EdgeS002G011082P08LogY q11EdgeS002G011082P08LogH0 q11EdgeS002G011082P08LogP6 q11EdgeS002G011082P08LogPositive
    q11EdgeS002G011082P08LogDown_exact q11EdgeS002G011082P08LogUp_exact q11EdgeS002G011082P08LogY_exact q11EdgeS002G011082P08LogH0_exact q11EdgeS002G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08LogDown = N3.frac (733376247307) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P08LogUp = N3.frac (183344061827) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082P08LogY = N3.frac (-366135380469) (1832887875083) := rfl
  have hBridge7 : q11EdgeS002G011082P08LogH0 = N3.frac (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908) (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865) := rfl
  have hBridge8 : q11EdgeS002G011082P08LogP6 = N3.frac (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761) (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733376247307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733376247306 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1832887875083 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1832887875082 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366135380469 : Int) * 1 < (0 : Int) * 1832887875083 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366135380468 rfl
  have hBridge16 : q11EdgeS002G011082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P08LogY) = N3.frac (366135380469) (1832887875083) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366135380469) (1832887875083))
  have hInt18 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366135380469 : Int) * (166993183748627389974696592888860210397140823325281828581472687296708757791364453360736303049066245104834932811564830095876908 : Int) * (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) = (-61142112867533317084899973320200832965512544937973972054329540927712324125425592253875392022850354426643946916404340950413233458771309852 : Int) * 1832887875083 * 164747833570550440178448654068373868179658177022440871831265489079366818433066752386592640809712215374466924407530834834827865 := rfl
  have hBridge22 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0) = N3.frac (-61142112867533317084899973320200832965512544937973972054329540927712324125425592253875392022850354426643946916404340950413233458771309852) (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61142112867533317084899973320200832965512544937973972054329540927712324125425592253875392022850354426643946916404340950413233458771309852 : Int) * (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) = (-122284225735066634169799946640401665931025089875947944108659081855424648250851184507750784045700708853287893832808681900826466917542619704 : Int) * 1 * 301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) = N3.frac (-122284225735066634169799946640401665931025089875947944108659081855424648250851184507750784045700708853287893832808681900826466917542619704) (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2634915411726083832242424444897400948899246995839029458145241420136236049013103333455469164485209559808804772225592573716638651127928145429202435770637648418363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366135380469 : Int) * (5803638765386722673868857727558200326829135145889227152129254014788639920940385003694636801555640369230810643864456063140924838038806703761 : Int) * (2634915411726083832242424444897400948899246995839029458145241420136236049013103333455469164485209559808804772225592573716638651127928145429202435770637648418363 : Int) = (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 1832887875083 * 1437575886417364746695038926438264925509898420284823963528920737261866401849795870411296221402016734620189128182277312559290968186205604677125910161 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) = N3.frac (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909) (2634915411726083832242424444897400948899246995839029458145241420136236049013103333455469164485209559808804772225592573716638651127928145429202435770637648418363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1832887875083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366135380469 : Int) * (-366135380469 : Int) * (3359477962626275012256889 : Int) = (134055116831179386659961 : Int) * 1832887875083 * 1832887875083 := rfl
  have hBridge37 : (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) = N3.frac (134055116831179386659961) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P08LogY ^ 2) = (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogY) := pow_two q11EdgeS002G011082P08LogY
  have hBridge39 : (q11EdgeS002G011082P08LogY ^ 2) = N3.frac (134055116831179386659961) (3359477962626275012256889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359477962626275012256889 - (134055116831179386659961 : Int) * 1) * (3359477962626275012256889 : Int) = (3225422845795095625596928 : Int) * 1 * 3359477962626275012256889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2)) = N3.frac (3225422845795095625596928) (3359477962626275012256889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2634915411726083832242424444897400948899246995839029458145241420136236049013103333455469164485209559808804772225592573716638651127928145429202435770637648418363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359477962626275012256889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2529772917181162871359958784183228315013857113007932474869809916913360701254324667352966925165801522734252354959339277884617189355225986212831324123282618187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225422845795095625596928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 3359477962626275012256889 * (2529772917181162871359958784183228315013857113007932474869809916913360701254324667352966925165801522734252354959339277884617189355225986212831324123282618187776 : Int) = (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 2634915411726083832242424444897400948899246995839029458145241420136236049013103333455469164485209559808804772225592573716638651127928145429202435770637648418363 * (3225422845795095625596928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))) = N3.frac (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909) (2529772917181162871359958784183228315013857113007932474869809916913360701254324667352966925165801522734252354959339277884617189355225986212831324123282618187776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2529772917181162871359958784183228315013857113007932474869809916913360701254324667352966925165801522734252354959339277884617189355225986212831324123282618187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * (1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 : Int) = (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 1 * 2529772917181162871359958784183228315013857113007932474869809916913360701254324667352966925165801522734252354959339277884617189355225986212831324123282618187776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2)))) = N3.frac (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909) (1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G011082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G011082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183344061827 : Int) * 1099511627776 - (733376247307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733376247307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733376247307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733376247307 : Int) = (1 : Int) * 1099511627776 * (733376247307 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) / q11EdgeS002G011082P08LogDown) = N3.frac (1) (733376247307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122284225735066634169799946640401665931025089875947944108659081855424648250851184507750784045700708853287893832808681900826466917542619704 : Int) * 1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 - (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795) * (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) = (-17928106227383407170977639929819523616089865465461875953226888930436017249808062778076523579779046889267828218951126318154435072201243434735049451291856238294511 : Int) * 301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 * 1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) = N3.frac (-17928106227383407170977639929819523616089865465461875953226888930436017249808062778076523579779046889267828218951126318154435072201243434735049451291856238294511) (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17928106227383407170977639929819523616089865465461875953226888930436017249808062778076523579779046889267828218951126318154435072201243434735049451291856238294511 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) * (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Int) = (1216719690335715922712379006723092495311979097545792098358922791874941123934689966856643359867175672676101160258819957250121685802958541292129244670060258215475136605740720961 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogK : Rat) * L2.lo)) = N3.frac (1216719690335715922712379006723092495311979097545792098358922791874941123934689966856643359867175672676101160258819957250121685802958541292129244670060258215475136605740720961) (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122284225735066634169799946640401665931025089875947944108659081855424648250851184507750784045700708853287893832808681900826466917542619704 : Int) * 1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 + (2124917487469505134117963228289952423004505544994372004673209762169784430072549943595077816032343637661258495968607481143836402739870696268281508243909 : Int) * 301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795) * (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) = (-17928106078639183048112280541562097635793195855146487803620848603311333897923152672998027528123599767003773582663031600351911392132695242944100712512150661220881 : Int) * 301964306597653929065347060886803122241018825367947105576818153201511389776881995444957504352438890986455124211185580583208680761927587795 * 1264886458590581435679979392091614157506928556503966237434904958456680350627162333676483462582900761367126177479669638942308594677612993106415662061641309093888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) = N3.frac (-17928106078639183048112280541562097635793195855146487803620848603311333897923152672998027528123599767003773582663031600351911392132695242944100712512150661220881) (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733376247307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17928106078639183048112280541562097635793195855146487803620848603311333897923152672998027528123599767003773582663031600351911392132695242944100712512150661220881 : Int) * 733376247307 + (1 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) * (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) = (-17928106078578816999698200976498577311213191076417022036770490238913472978825454503194939613893499359181646911785925147990199223824720080035438796515074006567441 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 * 733376247307 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) / q11EdgeS002G011082P08LogDown)) = N3.frac (-17928106078578816999698200976498577311213191076417022036770490238913472978825454503194939613893499359181646911785925147990199223824720080035438796515074006567441) (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17928106078578816999698200976498577311213191076417022036770490238913472978825454503194939613893499359181646911785925147990199223824720080035438796515074006567441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080) * (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Int) = (1216719704526827503687311675349078275563050423588736092115135139954639981174683057336262174159844798401356957488167443442070124884943232155032024782374357192163001688687254719 : Int) * 44271026050670350248799278723206495512742499477638818310221673545983812271950681678676921190401526647849416211788437362980800813716454758724548172157445818286080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) / q11EdgeS002G011082P08LogDown)) + ((q11EdgeS002G011082P08LogK : Rat) * L2.hi)) = N3.frac (1216719704526827503687311675349078275563050423588736092115135139954639981174683057336262174159844798401356957488167443442070124884943232155032024782374357192163001688687254719) (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316862386351 : Int) * 4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 ≤ (1216719690335715922712379006723092495311979097545792098358922791874941123934689966856643359867175672676101160258819957250121685802958541292129244670060258215475136605740720961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4159077589642327764503261710029668046307881896307815441142149481152866126255854282524994152745446080255968964427617379692252106872794792636180490582288594633943650036913012736 rfl
  have hInt115 : (1216719690335715922712379006723092495311979097545792098358922791874941123934689966856643359867175672676101160258819957250121685802958541292129244670060258215475136605740720961 : Int) * 1099511627776 < ((316862386351 : Int)+1) * 4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62936460905305430305629464592533445309559231244104334841820545434030033102235324587596750575012012228449543318930067796609054713628581418208335040026413366056349963086987263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogK : Rat) * L2.lo))) = N3.frac (316862386351) 1099511627776 := root129_rdn_cert (316862386351 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316862390048 : Int)-1) * 4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 < (1216719704526827503687311675349078275563050423588736092115135139954639981174683057336262174159844798401356957488167443442070124884943232155032024782374357192163001688687254719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2887341114183091283798710882857822693601645918507742753809729519816506738995197449316699970287134423465609674431163300956761450834394101341356058558869441050760240672427474943 rfl
  have hInt119 : (1216719704526827503687311675349078275563050423588736092115135139954639981174683057336262174159844798401356957488167443442070124884943232155032024782374357192163001688687254719 : Int) * 1099511627776 ≤ (316862390048 : Int) * 4222014050547633194808891174622201491617441127551919775983970026586896159358089607112590903320458092484418507746547447488861161586423374054388825622315008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1334672936364541911010180291764378798015795209044177022174240506770389420362892157795890933033323669018808833315384146532099710752029272713032767063445566949239759327572525056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) / q11EdgeS002G011082P08LogDown)) + ((q11EdgeS002G011082P08LogK : Rat) * L2.hi))) = N3.frac (316862390048) 1099511627776 := root129_rup_cert (316862390048 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P08LogPositive.lo = N3.frac (316862386351) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G011082P08LogPositive.hi = N3.frac (9901949689) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316862386351 : Int) * 1099511627776 = (316862386351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogK : Rat) * L2.lo))) = q11EdgeS002G011082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316862390048 : Int) * 34359738368 = (9901949689 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P08LogY * q11EdgeS002G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P08LogY) * q11EdgeS002G011082P08LogP6) / ((1 : Rat) - (q11EdgeS002G011082P08LogY ^ 2))))) + ((q11EdgeS002G011082P08LogUp - q11EdgeS002G011082P08LogDown) / q11EdgeS002G011082P08LogDown)) + ((q11EdgeS002G011082P08LogK : Rat) * L2.hi))) = q11EdgeS002G011082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P08LogValue : QI := ⟨((316862386351 : Rat) / 1099511627776), ((9901949689 : Rat) / 34359738368)⟩
theorem q11EdgeS002G011082P08LogValue_exact : logI q11EdgeS002G011082P08LogArgument = q11EdgeS002G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P08LogArgument q11EdgeS002G011082P08LogK q11EdgeS002G011082P08LogPositive q11EdgeS002G011082P08LogValue q11EdgeS002G011082P08LogK_exact q11EdgeS002G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08LogArgument = N3.frac (8222777563165550002200823084210774758721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (8222777563165550002200823084210774758721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8222777563165550002200823084210774758720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P08LogPositive.lo = N3.frac (316862386351) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082P08LogPositive.hi = N3.frac (9901949689) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G011082P08LogValue.lo = N3.frac (316862386351) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082P08LogValue.hi = N3.frac (9901949689) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316862386351 : Int) * 1099511627776 = (316862386351 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082P08LogPositive.lo = q11EdgeS002G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9901949689 : Int) * 34359738368 = (9901949689 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G011082P08LogPositive.hi = q11EdgeS002G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P08AtanMagnitude : Rat := ((12829029657242474473 : Rat) / 1796603756250000000)
def q11EdgeS002G011082P08AtanReduced : Rat := ((1796603756250000000 : Rat) / 12829029657242474473)
def q11EdgeS002G011082P08AtanRatio : Rat := ((-5642614632242474473 : Rat) / 53112722385219897892)
def q11EdgeS002G011082P08AtanDown : Rat := ((-116810438641 : Rat) / 1099511627776)
def q11EdgeS002G011082P08AtanUp : Rat := ((-7300652415 : Rat) / 68719476736)
def q11EdgeS002G011082P08AtanIndex : Nat := 1
theorem q11EdgeS002G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P08AtanArgument = q11EdgeS002G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P08AtanArgument = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1796603756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796603756249999999 rfl
  have hInt5 : (0 : Int) * 1796603756250000000 ≤ (12829029657242474473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12829029657242474473 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P08AtanMagnitude = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hInt8 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12829029657242474473 : Int) * 1796603756250000000 = (12829029657242474473 : Int) * 1796603756250000000 := rfl
  have hBridge11 : q11EdgeS002G011082P08AtanArgument = q11EdgeS002G011082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P08AtanMagnitude = q11EdgeS002G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P08AtanMagnitude = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1796603756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796603756249999999 rfl
  have hInt5 : (1 : Int) * 1796603756250000000 < (12829029657242474473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11032425900992474472 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1796603756250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1796603756250000000 * (12829029657242474473 : Int) = (1796603756250000000 : Int) * 1 * (12829029657242474473 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P08AtanMagnitude) = N3.frac (1796603756250000000) (12829029657242474473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P08AtanReduced = N3.frac (1796603756250000000) (12829029657242474473) := rfl
  have hInt14 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1796603756250000000 : Int) * 12829029657242474473 = (1796603756250000000 : Int) * 12829029657242474473 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P08AtanMagnitude) = q11EdgeS002G011082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P08AtanIndex_exact : atIdx q11EdgeS002G011082P08AtanReduced = q11EdgeS002G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P08AtanReduced = N3.frac (1796603756250000000) (12829029657242474473) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12829029657242474473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12829029657242474472 rfl
  have hInt12 : (1 : Int) * 12829029657242474473 ≤ (1796603756250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1543800392757525527 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G011082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12829029657242474473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12829029657242474472 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1796603756250000000 : Int) * 8 < (3 : Int) * 12829029657242474473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24114258921727423418 rfl
  have hBridge25 : q11EdgeS002G011082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G011082P08AtanIndex]
theorem q11EdgeS002G011082P08AtanRatio_exact : (q11EdgeS002G011082P08AtanReduced - (q11EdgeS002G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P08AtanReduced * ((q11EdgeS002G011082P08AtanIndex : Rat) / 4)) = q11EdgeS002G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P08AtanReduced = N3.frac (1796603756250000000) (12829029657242474473) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G011082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G011082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51316118628969897892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1796603756250000000 : Int) * 4 - (1 : Int) * 12829029657242474473) * (51316118628969897892 : Int) = (-5642614632242474473 : Int) * 12829029657242474473 * 4 := rfl
  have hBridge16 : (q11EdgeS002G011082P08AtanReduced - ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5642614632242474473) (51316118628969897892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1796603756250000000 : Int) * (1 : Int) * (12829029657242474473 : Int) = (449150939062500000 : Int) * 12829029657242474473 * 4 := rfl
  have hBridge22 : (q11EdgeS002G011082P08AtanReduced * ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (449150939062500000) (12829029657242474473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12829029657242474473 + (449150939062500000 : Int) * 1) * (12829029657242474473 : Int) = (13278180596304974473 : Int) * 1 * 12829029657242474473 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P08AtanReduced * ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13278180596304974473) (12829029657242474473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (51316118628969897892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12829029657242474473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53112722385219897892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13278180596304974473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5642614632242474473 : Int) * 12829029657242474473 * (53112722385219897892 : Int) = (-5642614632242474473 : Int) * 51316118628969897892 * (13278180596304974473 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P08AtanReduced - ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P08AtanReduced * ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5642614632242474473) (53112722385219897892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P08AtanRatio = N3.frac (-5642614632242474473) (53112722385219897892) := rfl
  have hInt35 : (53112722385219897892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (53112722385219897892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5642614632242474473 : Int) * 53112722385219897892 = (-5642614632242474473 : Int) * 53112722385219897892 := rfl
  have hBridge38 : ((q11EdgeS002G011082P08AtanReduced - ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P08AtanReduced * ((q11EdgeS002G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P08AtanDown_exact : rdn q11EdgeS002G011082P08AtanRatio = q11EdgeS002G011082P08AtanDown := by
  have hBridge1 : q11EdgeS002G011082P08AtanRatio = N3.frac (-5642614632242474473) (53112722385219897892) := rfl
  have hInt2 : 0 < (53112722385219897892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-116810438641 : Int) * 53112722385219897892 ≤ (-5642614632242474473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25597327071393482724 rfl
  have hInt4 : (-5642614632242474473 : Int) * 1099511627776 < ((-116810438641 : Int)+1) * 53112722385219897892 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27515395313826415167 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P08AtanRatio) = N3.frac (-116810438641) 1099511627776 := root129_rdn_cert (-116810438641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116810438641 : Int) * 1099511627776 = (-116810438641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P08AtanRatio) = q11EdgeS002G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P08AtanUp_exact : rup q11EdgeS002G011082P08AtanRatio = q11EdgeS002G011082P08AtanUp := by
  have hBridge1 : q11EdgeS002G011082P08AtanRatio = N3.frac (-5642614632242474473) (53112722385219897892) := rfl
  have hInt2 : 0 < (53112722385219897892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-116810438640 : Int)-1) * 53112722385219897892 < (-5642614632242474473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25597327071393482723 rfl
  have hInt4 : (-5642614632242474473 : Int) * 1099511627776 ≤ (-116810438640 : Int) * 53112722385219897892 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27515395313826415168 rfl
  have hBridge5 : (rup q11EdgeS002G011082P08AtanRatio) = N3.frac (-116810438640) 1099511627776 := root129_rup_cert (-116810438640 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P08AtanUp = N3.frac (-7300652415) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-116810438640 : Int) * 68719476736 = (-7300652415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P08AtanRatio) = q11EdgeS002G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P08AtanH0 : Rat := ((8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082P08AtanH1 : Rat := ((2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082P08AtanH2 : Rat := ((1214639717926920985630345266813225697703054120147562778678328663493712875493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082P08AtanH3 : Rat := ((143430245136994772207171747258652017100194396195455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082P08AtanH4 : Rat := ((13175381908581395488426007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P08AtanP1 : Rat := ((13644678575502825926881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P08AtanP2 : Rat := ((186177253428785826928188228461893736758388161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P08AtanP3 : Rat := ((2540328781105714010970196053212808968876253995104415722406402055841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P08AtanP4 : Rat := ((34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P08AtanP5 : Rat := ((472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P08AtanP6 : Rat := ((6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P08AtanH6_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 6 0 = q11EdgeS002G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P08AtanH5_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 5 1 = q11EdgeS002G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13644678575502825926881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH6)) = q11EdgeS002G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 5 0 q11EdgeS002G011082P08AtanH6 q11EdgeS002G011082P08AtanH5 q11EdgeS002G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ee7e4810cb2b9640 : q11EdgeS002G011082P08AtanH4 = N3.frac (13175381908581395488426007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanH4_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 4 2 = q11EdgeS002G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH4 = N3.frac (13175381908581395488426007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee7e4810cb2b9640
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13644678575502825926881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13644678575502825926881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH5) = N3.frac (-13644678575502825926881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13644678575502825926881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13175381908581395488426007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH5)) = N3.frac (13175381908581395488426007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13175381908581395488426007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13175381908581395488426007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH5)) = q11EdgeS002G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 4 1 q11EdgeS002G011082P08AtanH5 q11EdgeS002G011082P08AtanH4 q11EdgeS002G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2505192a932878b : q11EdgeS002G011082P08AtanH3 = N3.frac (143430245136994772207171747258652017100194396195455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanH3_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 3 3 = q11EdgeS002G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH3 = N3.frac (143430245136994772207171747258652017100194396195455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2505192a932878b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH4 = N3.frac (13175381908581395488426007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee7e4810cb2b9640
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13644678575502825926881 : Int) * (13175381908581395488426007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-179773851252088099284721597180000263677560794167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH4) = N3.frac (-179773851252088099284721597180000263677560794167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-179773851252088099284721597180000263677560794167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143430245136994772207171747258652017100194396195455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH4)) = N3.frac (143430245136994772207171747258652017100194396195455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143430245136994772207171747258652017100194396195455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143430245136994772207171747258652017100194396195455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH4)) = q11EdgeS002G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 3 2 q11EdgeS002G011082P08AtanH4 q11EdgeS002G011082P08AtanH3 q11EdgeS002G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a905c7f52fa9a82 : q11EdgeS002G011082P08AtanH2 = N3.frac (1214639717926920985630345266813225697703054120147562778678328663493712875493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanH2_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 2 4 = q11EdgeS002G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH2 = N3.frac (1214639717926920985630345266813225697703054120147562778678328663493712875493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a905c7f52fa9a82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH3 = N3.frac (143430245136994772207171747258652017100194396195455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2505192a932878b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13644678575502825926881 : Int) * (143430245136994772207171747258652017100194396195455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1957059592899870954175980240323366753078444077448231859988886800414525855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH3) = N3.frac (-1957059592899870954175980240323366753078444077448231859988886800414525855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1957059592899870954175980240323366753078444077448231859988886800414525855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214639717926920985630345266813225697703054120147562778678328663493712875493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH3)) = N3.frac (1214639717926920985630345266813225697703054120147562778678328663493712875493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214639717926920985630345266813225697703054120147562778678328663493712875493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214639717926920985630345266813225697703054120147562778678328663493712875493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH3)) = q11EdgeS002G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 2 3 q11EdgeS002G011082P08AtanH3 q11EdgeS002G011082P08AtanH2 q11EdgeS002G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_510659844927fa6c : q11EdgeS002G011082P08AtanH1 = N3.frac (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanH1_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 1 5 = q11EdgeS002G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH1 = N3.frac (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_510659844927fa6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH2 = N3.frac (1214639717926920985630345266813225697703054120147562778678328663493712875493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a905c7f52fa9a82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13644678575502825926881 : Int) * (1214639717926920985630345266813225697703054120147562778678328663493712875493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16573368536152254530341335368361107644913700725799911785367362122263115193810155786810851474827333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH2) = N3.frac (-16573368536152254530341335368361107644913700725799911785367362122263115193810155786810851474827333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16573368536152254530341335368361107644913700725799911785367362122263115193810155786810851474827333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH2)) = N3.frac (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH2)) = q11EdgeS002G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 1 4 q11EdgeS002G011082P08AtanH2 q11EdgeS002G011082P08AtanH1 q11EdgeS002G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0be8554a575dca06 : q11EdgeS002G011082P08AtanH0 = N3.frac (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanH0_exact : hsum (-q11EdgeS002G011082P08AtanDown ^ 2) 0 6 = q11EdgeS002G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge8 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (-13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P08AtanH0 = N3.frac (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0be8554a575dca06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P08AtanH1 = N3.frac (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_510659844927fa6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13644678575502825926881 : Int) * (2450491657952498890635908735257471584721210022596134037503465694912400668082829679489710358936917947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-33436171024712860719995175714977094702024354337160698326943552906953712850899587085136960334412793854298568493509718633307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH1) = N3.frac (-33436171024712860719995175714977094702024354337160698326943552906953712850899587085136960334412793854298568493509718633307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-33436171024712860719995175714977094702024354337160698326943552906953712850899587085136960334412793854298568493509718633307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH1)) = N3.frac (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P08AtanDown ^ 2)) * q11EdgeS002G011082P08AtanH1)) = q11EdgeS002G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P08AtanDown ^ 2) 0 5 q11EdgeS002G011082P08AtanH1 q11EdgeS002G011082P08AtanH0 q11EdgeS002G011082P08AtanH1_exact hBridge33
theorem q11EdgeS002G011082P08AtanP0_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_401387617398e0f7 : q11EdgeS002G011082P08AtanP1 = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP1_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP1 = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_401387617398e0f7
  have hBridge2 : q11EdgeS002G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP0 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13644678575502825926881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13644678575502825926881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP0 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 0 q11EdgeS002G011082P08AtanP0 q11EdgeS002G011082P08AtanP1 q11EdgeS002G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4206867a5dd2535 : q11EdgeS002G011082P08AtanP2 = N3.frac (186177253428785826928188228461893736758388161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP2_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP2 = N3.frac (186177253428785826928188228461893736758388161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4206867a5dd2535
  have hBridge2 : q11EdgeS002G011082P08AtanP1 = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_401387617398e0f7
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13644678575502825926881 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (186177253428785826928188228461893736758388161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP1 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (186177253428785826928188228461893736758388161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186177253428785826928188228461893736758388161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (186177253428785826928188228461893736758388161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP1 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 1 q11EdgeS002G011082P08AtanP1 q11EdgeS002G011082P08AtanP2 q11EdgeS002G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99371ec1e08ba2a9 : q11EdgeS002G011082P08AtanP3 = N3.frac (2540328781105714010970196053212808968876253995104415722406402055841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP3_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP3 = N3.frac (2540328781105714010970196053212808968876253995104415722406402055841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99371ec1e08ba2a9
  have hBridge2 : q11EdgeS002G011082P08AtanP2 = N3.frac (186177253428785826928188228461893736758388161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4206867a5dd2535
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186177253428785826928188228461893736758388161 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2540328781105714010970196053212808968876253995104415722406402055841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP2 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (2540328781105714010970196053212808968876253995104415722406402055841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2540328781105714010970196053212808968876253995104415722406402055841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2540328781105714010970196053212808968876253995104415722406402055841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP2 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 2 q11EdgeS002G011082P08AtanP2 q11EdgeS002G011082P08AtanP3 q11EdgeS002G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdadf4ef8c08b1f5 : q11EdgeS002G011082P08AtanP4 = N3.frac (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP4_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP4 = N3.frac (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdadf4ef8c08b1f5
  have hBridge2 : q11EdgeS002G011082P08AtanP3 = N3.frac (2540328781105714010970196053212808968876253995104415722406402055841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99371ec1e08ba2a9
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2540328781105714010970196053212808968876253995104415722406402055841 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP3 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP3 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 3 q11EdgeS002G011082P08AtanP3 q11EdgeS002G011082P08AtanP4 q11EdgeS002G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ce55781b5952e1d : q11EdgeS002G011082P08AtanP5 = N3.frac (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP5_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP5 = N3.frac (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ce55781b5952e1d
  have hBridge2 : q11EdgeS002G011082P08AtanP4 = N3.frac (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdadf4ef8c08b1f5
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34661969694286343949504310658433771485716683380976168391491338646164594620071594744961921 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP4 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP4 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 4 q11EdgeS002G011082P08AtanP4 q11EdgeS002G011082P08AtanP5 q11EdgeS002G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cf1a1f9bf46489b : q11EdgeS002G011082P08AtanP6 = N3.frac (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanP6_exact : (q11EdgeS002G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P08AtanP6 = N3.frac (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8cf1a1f9bf46489b
  have hBridge2 : q11EdgeS002G011082P08AtanP5 = N3.frac (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ce55781b5952e1d
  have hBridge3 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-116810438641 : Int) * (-116810438641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13644678575502825926881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P08AtanDown ^ 2) = (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanDown) := pow_two q11EdgeS002G011082P08AtanDown
  have hBridge10 : (q11EdgeS002G011082P08AtanDown ^ 2) = N3.frac (13644678575502825926881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472951435272357114241933012617505696114936276795522127210578631437415117364692321768187638333757861731875298401 : Int) * (13644678575502825926881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P08AtanP5 * (q11EdgeS002G011082P08AtanDown ^ 2)) = N3.frac (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P08AtanP5 * (q11EdgeS002G011082P08AtanDown ^ 2)) = q11EdgeS002G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P08AtanDown ^ 2) 5 q11EdgeS002G011082P08AtanP5 q11EdgeS002G011082P08AtanP6 q11EdgeS002G011082P08AtanP5_exact hBridge19
def q11EdgeS002G011082P08AtanSeries : QI := ⟨((-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333 : Rat) / (3465 * 2 ^ 520)), ((-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G011082P08AtanShifted : QI := ⟨((157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723 : Rat) / (330448150634765625 * 2 ^ 520)), ((157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G011082P08AtanPositive : QI := ⟨((1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G011082P08AtanValue : QI := ⟨((787062931825 : Rat) / 549755813888), ((393531465913 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dcfd64493185bace : q11EdgeS002G011082P08AtanSeries.lo = N3.frac (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ef298a7e0a60af3 : q11EdgeS002G011082P08AtanSeries.hi = N3.frac (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanSeries_exact : atser q11EdgeS002G011082P08AtanRatio = q11EdgeS002G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P08AtanRatio q11EdgeS002G011082P08AtanDown q11EdgeS002G011082P08AtanUp q11EdgeS002G011082P08AtanH0 q11EdgeS002G011082P08AtanP6 q11EdgeS002G011082P08AtanSeries
    q11EdgeS002G011082P08AtanDown_exact q11EdgeS002G011082P08AtanUp_exact q11EdgeS002G011082P08AtanH0_exact q11EdgeS002G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08AtanDown = N3.frac (-116810438641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P08AtanUp = N3.frac (-7300652415) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G011082P08AtanH0 = N3.frac (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0be8554a575dca06
  have hBridge7 : q11EdgeS002G011082P08AtanP6 = N3.frac (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8cf1a1f9bf46489b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-116810438641 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116810438640 rfl
  have hBridge11 : q11EdgeS002G011082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-116810438641 : Int) * (8914059656546425402437764755275459049850406217816098773631291117506390297437455152306584188781264792071105922392060345914533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1041255218553229758439340251767296390395659035735132286819253279839088524764215594603697562003934691564595541656589472982018792026669653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) = N3.frac (-1041255218553229758439340251767296390395659035735132286819253279839088524764215594603697562003934691564595541656589472982018792026669653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G011082P08AtanDown) = N3.frac (116810438641) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-116810438641) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (116810438641 : Int) * (6453270316114042650256252986493619014466441723057420379176566351851923496707978526029058800148947437275429481921007295395791282217281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (753809336294226052556215062405385885627363182244801118121547257948064326330033491109862994357779706282595751714856241487743439381084416680355121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) = N3.frac (753809336294226052556215062405385885627363182244801118121547257948064326330033491109862994357779706282595751714856241487743439381084416680355121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (753809336294226052556215062405385885627363182244801118121547257948064326330033491109862994357779706282595751714856241487743439381084416680355121 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (57985333561094311735093466338875837355951014018830855240119019842158794333079499316143307258290746637122750131912018575980264567775724360027317 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat)) = N3.frac (57985333561094311735093466338875837355951014018830855240119019842158794333079499316143307258290746637122750131912018575980264567775724360027317) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1041255218553229758439340251767296390395659035735132286819253279839088524764215594603697562003934691564595541656589472982018792026669653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (57985333561094311735093466338875837355951014018830855240119019842158794333079499316143307258290746637122750131912018575980264567775724360027317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) - (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat))) = N3.frac (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1041255218553229758439340251767296390395659035735132286819253279839088524764215594603697562003934691564595541656589472982018792026669653 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (57985333561094311735093466338875837355951014018830855240119019842158794333079499316143307258290746637122750131912018575980264567775724360027317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1258800318517272197273532910576119693258296591318494438756299182832240779071490876408839488841863793277743972935826125205150365940783763147123321387574596223523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) + (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat))) = N3.frac (-1258800318517272197273532910576119693258296591318494438756299182832240779071490876408839488841863793277743972935826125205150365940783763147123321387574596223523) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7300652415 : Int) * 1099511627776 - (-116810438641 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G011082P08AtanUp - q11EdgeS002G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1258800318517272197273532910576119693258296591318494438756299182832240779071490876408839488841863793277743972935826125205150365940783763147123321387574596223523 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) + (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P08AtanUp - q11EdgeS002G011082P08AtanDown)) = N3.frac (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G011082P08AtanSeries.lo = N3.frac (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcfd64493185bace
  have hBridge53 : q11EdgeS002G011082P08AtanSeries.hi = N3.frac (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ef298a7e0a60af3
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) - (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat))) = q11EdgeS002G011082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G011082P08AtanDown * q11EdgeS002G011082P08AtanH0) + (((-q11EdgeS002G011082P08AtanDown) * q11EdgeS002G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P08AtanUp - q11EdgeS002G011082P08AtanDown)) = q11EdgeS002G011082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_61c0f9ad20f818e4 : q11EdgeS002G011082P08AtanShifted.lo = N3.frac (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1f2811810f44eaa : q11EdgeS002G011082P08AtanShifted.hi = N3.frac (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanShifted_exact : atanS q11EdgeS002G011082P08AtanReduced = q11EdgeS002G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P08AtanReduced q11EdgeS002G011082P08AtanRatio q11EdgeS002G011082P08AtanIndex q11EdgeS002G011082P08AtanSeries q11EdgeS002G011082P08AtanShifted
    q11EdgeS002G011082P08AtanIndex_exact q11EdgeS002G011082P08AtanRatio_exact q11EdgeS002G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G011082P08AtanSeries.lo = N3.frac (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcfd64493185bace
  have hBridge9 : q11EdgeS002G011082P08AtanSeries.hi = N3.frac (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ef298a7e0a60af3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1258800318517674035635111294156443890980025000871371179283449680659054803878997036853567729772124666397043927810021385863564516229515306380578007157389585530333 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G011082P08AtanSeries.lo) = N3.frac (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1258800318506455338546687997494382458857063270069075546191965057794513800206388963333829000968146932630628973255757324888814691992451035911394587478988300763683 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G011082P08AtanSeries.hi) = N3.frac (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G011082P08AtanShifted.lo = N3.frac (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61c0f9ad20f818e4
  have hBridge21 : q11EdgeS002G011082P08AtanShifted.hi = N3.frac (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f2811810f44eaa
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G011082P08AtanSeries.lo) = q11EdgeS002G011082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G011082P08AtanSeries.hi) = q11EdgeS002G011082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G011082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a193347d7247ec33 : q11EdgeS002G011082P08AtanPositive.lo = N3.frac (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdc15d57871c09d8 : q11EdgeS002G011082P08AtanPositive.hi = N3.frac (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P08AtanPositive_exact : atanP q11EdgeS002G011082P08AtanMagnitude = q11EdgeS002G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P08AtanMagnitude q11EdgeS002G011082P08AtanReduced q11EdgeS002G011082P08AtanShifted q11EdgeS002G011082P08AtanPositive
    q11EdgeS002G011082P08AtanReduced_exact q11EdgeS002G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08AtanMagnitude = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1796603756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796603756249999999 rfl
  have hInt7 : (1 : Int) * 1796603756250000000 < (12829029657242474473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11032425900992474472 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P08AtanShifted.lo = N3.frac (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61c0f9ad20f818e4
  have hBridge24 : q11EdgeS002G011082P08AtanShifted.hi = N3.frac (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1f2811810f44eaa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (157813557938138641496231858209970344080907536747581249471221713465359484871753900907204535259761383279267914226656905055512829900354970350575695153882667202233080781852382541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P08AtanShifted.hi) = N3.frac (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (157813557937068743166286311053215469395107554955978861033061464119624167935627202469912757083029261622180624062743559622492604761115110612961821923251763678076456082447788723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P08AtanShifted.lo) = N3.frac (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P08AtanPositive.lo = N3.frac (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a193347d7247ec33
  have hBridge46 : q11EdgeS002G011082P08AtanPositive.hi = N3.frac (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdc15d57871c09d8
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P08AtanShifted.hi) = q11EdgeS002G011082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P08AtanShifted.lo) = q11EdgeS002G011082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P08AtanValue_exact : atanI q11EdgeS002G011082P08AtanArgument = q11EdgeS002G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P08AtanArgument q11EdgeS002G011082P08AtanMagnitude q11EdgeS002G011082P08AtanPositive q11EdgeS002G011082P08AtanValue
    q11EdgeS002G011082P08AtanMagnitude_exact q11EdgeS002G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08AtanArgument = N3.frac (12829029657242474473) (1796603756250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1796603756250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1796603756249999999 rfl
  have hInt7 : (0 : Int) * 1796603756250000000 ≤ (12829029657242474473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12829029657242474473 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P08AtanPositive.lo = N3.frac (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a193347d7247ec33
  have hBridge10 : q11EdgeS002G011082P08AtanPositive.hi = N3.frac (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdc15d57871c09d8
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1574125863650 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 316805237073481690038778842053858438619848857373101294401253139956507448692669520908093711179598084815146132472140837815687281788291509714770923187986905851765938243453845504 rfl
  have hInt13 : (1623830517328053430040150343933521844913664218170259254981684619355611065450146226216534383794076105296630303157793332976043263596547498526893825767549251578034989966774233779 : Int) * 1099511627776 < ((1574125863650 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 817424608562531467920791387896904667623217611580820655154707319088802911761550212358959375811327705637636103578058726789006497604857778978207411621731878148234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P08AtanPositive.lo) = N3.frac (1574125863650) 1099511627776 := root129_rdn_cert (1574125863650 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1574125863652 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 358941051986215531082599698285336236465456163823597623679226462480771531237815158611971303940971580347552915701574978124667894441662887745804285042299284708716702187957256191 rfl
  have hInt17 : (1623830517329123328375767040318456785389262051111615458951060201046115992134052726949052713773079325620052858756661307361327399916038356087531167895145901545656506340227421517 : Int) * 1099511627776 ≤ (1574125863652 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 775288793649797626876970531665426869777610305130324325876733996564538829216404574655081783049954210105229320348624586480025884951486400947174049767419499291283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS002G011082P08AtanPositive.hi) = N3.frac (1574125863652) 1099511627776 := root129_rup_cert (1574125863652 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P08AtanValue.lo = N3.frac (787062931825) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082P08AtanValue.hi = N3.frac (393531465913) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574125863650 : Int) * 549755813888 = (787062931825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P08AtanPositive.lo) = q11EdgeS002G011082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574125863652 : Int) * 274877906944 = (393531465913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P08AtanPositive.hi) = q11EdgeS002G011082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P08 : EV := ⟨⟨((-412142503465 : Rat) / 549755813888), ((-412142502407 : Rat) / 549755813888)⟩, ⟨((316862386351 : Rat) / 2199023255552), ((9901949689 : Rat) / 68719476736)⟩, ⟨((787062931825 : Rat) / 549755813888), ((393531465913 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G011082P08AtU_exact : edge q11EdgeS002G011082P08U q11EdgeS002G011082Y = q11EdgeS002G011082P08 := by
  refine q11Edge082_exact q11EdgeS002G011082P08U q11EdgeS002G011082Y q11EdgeS002G011082P08LogArgument q11EdgeS002G011082P08AtanArgument q11EdgeS002G011082P08LogValue q11EdgeS002G011082P08AtanValue q11EdgeS002G011082P08
    q11EdgeS002G011082P08LogArgument_exact q11EdgeS002G011082P08AtanArgument_exact q11EdgeS002G011082P08LogValue_exact q11EdgeS002G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P08U = N3.frac (89803207600697321311) (78511046564278445000) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (78511046564278445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78511046564278444999 rfl
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (89803207600697321311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89803207600697321311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P08LogValue.lo = N3.frac (316862386351) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082P08LogValue.hi = N3.frac (9901949689) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316862386351 : Int) * (2199023255552 : Int) = (316862386351 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) = N3.frac (316862386351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (9901949689 : Int) * (68719476736 : Int) = (9901949689 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) = N3.frac (9901949689) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P08AtanValue.lo = N3.frac (787062931825) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082P08AtanValue.hi = N3.frac (393531465913) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316862386351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1882160869201 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1882160869201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89803207600697321311 : Int) * (-1882160869201 : Int) * (172647617212574250553720176640000 : Int) = (-169024083274766320012424140842511 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169024083274766320012424140842511) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (787062931825 : Int) * (539523803789294532980375552 : Int) = (123728519225669108419921875 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.lo) = N3.frac (123728519225669108419921875) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169024083274766320012424140842511 : Int) * 539523803789294532980375552 + (123728519225669108419921875 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (-129430957122552205318049140842511 : Int) * 172647617212574250553720176640000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.lo)) = N3.frac (-129430957122552205318049140842511) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((9901949689 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-58817527047 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-58817527047) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5395238037892945329803755520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89803207600697321311 : Int) * (-58817527047 : Int) * (5395238037892945329803755520000 : Int) = (-5282002591961370672270191998617 : Int) * 78511046564278445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5282002591961370672270191998617) (5395238037892945329803755520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (393531465913 : Int) * (269761901894647266490187776 : Int) = (61864259612913155624296875 : Int) * 15702209312855689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.hi) = N3.frac (61864259612913155624296875) (269761901894647266490187776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5395238037892945329803755520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5395238037892945329803755520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5282002591961370672270191998617 : Int) * 269761901894647266490187776 + (61864259612913155624296875 : Int) * 5395238037892945329803755520000) * (5395238037892945329803755520000 : Int) = (-4044717399703107559784254498617 : Int) * 5395238037892945329803755520000 * 269761901894647266490187776 := rfl
  have hBridge77 : ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.hi)) = N3.frac (-4044717399703107559784254498617) (5395238037892945329803755520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-824285006930 : Int) * 172647617212574250553720176640000 ≤ (-129430957122552205318049140842511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91717012026017498475670446014464 rfl
  have hInt80 : (-129430957122552205318049140842511 : Int) * 1099511627776 < ((-824285006930 : Int)+1) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80930605186556752078049730625535 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.lo))) = N3.frac (-824285006930) 1099511627776 := root129_rdn_cert (-824285006930 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5395238037892945329803755520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-824285004814 : Int)-1) * 5395238037892945329803755520000 < (-4044717399703107559784254498617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183781447823482659254418014207 rfl
  have hInt84 : (-4044717399703107559784254498617 : Int) * 1099511627776 ≤ (-824285004814 : Int) * 5395238037892945329803755520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4211456590069462670549337505792 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.hi))) = N3.frac (-824285004814) 1099511627776 := root129_rup_cert (-824285004814 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P08.g.lo = N3.frac (-412142503465) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-824285006930 : Int) * 549755813888 = (-412142503465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.lo))) = q11EdgeS002G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P08.g.hi = N3.frac (-412142502407) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-824285004814 : Int) * 549755813888 = (-412142502407 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P08AtanValue.hi))) = q11EdgeS002G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P08.l.lo = N3.frac (316862386351) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316862386351 : Int) * 2199023255552 = (316862386351 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.lo) = q11EdgeS002G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P08.l.hi = N3.frac (9901949689) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (9901949689 : Int) * 68719476736 = (9901949689 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P08LogValue.hi) = q11EdgeS002G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P08.a.lo = N3.frac (787062931825) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (787062931825 : Int) * 549755813888 = (787062931825 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082P08AtanValue.lo = q11EdgeS002G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P08.a.hi = N3.frac (393531465913) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (393531465913 : Int) * 274877906944 = (393531465913 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G011082P08AtanValue.hi = q11EdgeS002G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P08_exact : edge (q11EdgeS002G011082X - pinnedEdge 8) q11EdgeS002G011082Y = q11EdgeS002G011082P08 := by
  rw [q11EdgeS002G011082P08U_exact]
  exact q11EdgeS002G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
