/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082P08U : Rat := ((287596763324832037751 : Rat) / 365191213166096245000)
def q11EdgeS004G023082P08LogArgument : Rat := ((169061270451271116258684902775467089138001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082P08AtanArgument : Rat := ((287596763324832037751 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082P08U_exact : q11EdgeS004G023082X - pinnedEdge 8 = q11EdgeS004G023082P08U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (40 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (287596763324832037751 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 8) = N3.frac (287596763324832037751) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P08U = N3.frac (287596763324832037751) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (287596763324832037751 : Int) * 365191213166096245000 = (287596763324832037751 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 8) = q11EdgeS004G023082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P08LogArgument_exact : q11EdgeS004G023082P08U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P08LogArgument := by
  have hBridge1 : q11EdgeS004G023082P08U = N3.frac (287596763324832037751) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287596763324832037751 : Int) * (287596763324832037751 : Int) * (133364622173725147400178332603100025000000 : Int) = (82711898274919454257278652775467089138001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082P08U * q11EdgeS004G023082P08U) = N3.frac (82711898274919454257278652775467089138001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08U ^ 2) = (q11EdgeS004G023082P08U * q11EdgeS004G023082P08U) := pow_two q11EdgeS004G023082P08U
  have hBridge8 : (q11EdgeS004G023082P08U ^ 2) = N3.frac (82711898274919454257278652775467089138001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((82711898274919454257278652775467089138001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P08U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P08LogArgument = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 = (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P08U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P08AtanArgument_exact : q11EdgeS004G023082P08U / q11EdgeS004G023082Y = q11EdgeS004G023082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P08U = N3.frac (287596763324832037751) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (287596763324832037751 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (287596763324832037751 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P08U / q11EdgeS004G023082Y) = N3.frac (287596763324832037751) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P08AtanArgument = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (287596763324832037751 : Int) * 293852636837500000000 = (287596763324832037751 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P08U / q11EdgeS004G023082Y) = q11EdgeS004G023082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P08LogK : Int := 0
def q11EdgeS004G023082P08LogDown : Rat := ((348452291241 : Rat) / 274877906944)
def q11EdgeS004G023082P08LogUp : Rat := ((1393809164965 : Rat) / 1099511627776)
def q11EdgeS004G023082P08LogY : Rat := ((73574384297 : Rat) / 623330198185)
theorem q11EdgeS004G023082P08LogK_exact : logRed q11EdgeS004G023082P08LogArgument = q11EdgeS004G023082P08LogK := by
  have hBridge1 : q11EdgeS004G023082P08LogArgument = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20304889383980370845001144529626354862001 : Int) * 169061270451271116258684902775467089138001 + (-25739737718122948069556035752680626447296 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P08LogArgument.num = (169061270451271116258684902775467089138001 : Int) ∧ q11EdgeS004G023082P08LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (20304889383980370845001144529626354862001) (-25739737718122948069556035752680626447296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 169061270451271116258684902775467089138001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (169061270451271116258684902775467089138001 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 169061270451271116258684902775467089138001 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169061270451271116258684902775467089138001 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P08LogArgument / pow2z (0 : Int)) = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (169061270451271116258684902775467089138001 : Int) * 3 ≤ (4 : Int) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26274677341087240824658622085998832585997 rfl
  have hBridge42 : (q11EdgeS004G023082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt45 : (2 : Int) * 133364622173725147400178332603100025000000 ≤ (169061270451271116258684902775467089138001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240454567006363053975698043120201217414003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 169061270451271116258684902775467089138001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G023082P08LogDown_exact : rdn (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK) = q11EdgeS004G023082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogArgument = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169061270451271116258684902775467089138001 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK) = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133364622173725147400178332603100025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1393809164964 : Int) * 133364622173725147400178332603100025000000 ≤ (169061270451271116258684902775467089138001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56468886788799237517417133822444108715776 rfl
  have hInt18 : (169061270451271116258684902775467089138001 : Int) * 1099511627776 < ((1393809164964 : Int)+1) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76895735384925909882761198780655916284223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK)) = N3.frac (1393809164964) 1099511627776 := root129_rdn_cert (1393809164964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P08LogDown = N3.frac (348452291241) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393809164964 : Int) * 274877906944 = (348452291241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK)) = q11EdgeS004G023082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P08LogUp_exact : rup (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK) = q11EdgeS004G023082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G023082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogArgument = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169061270451271116258684902775467089138001 : Int) * 1 * (133364622173725147400178332603100025000000 : Int) = (169061270451271116258684902775467089138001 : Int) * 133364622173725147400178332603100025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK) = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (133364622173725147400178332603100025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1393809164965 : Int)-1) * 133364622173725147400178332603100025000000 < (169061270451271116258684902775467089138001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56468886788799237517417133822444108715775 rfl
  have hInt18 : (169061270451271116258684902775467089138001 : Int) * 1099511627776 ≤ (1393809164965 : Int) * 133364622173725147400178332603100025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76895735384925909882761198780655916284224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK)) = N3.frac (1393809164965) 1099511627776 := root129_rup_cert (1393809164965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P08LogUp = N3.frac (1393809164965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393809164965 : Int) * 1099511627776 = (1393809164965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P08LogArgument / pow2z q11EdgeS004G023082P08LogK)) = q11EdgeS004G023082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P08LogY_exact : logCoordinate q11EdgeS004G023082P08LogDown = q11EdgeS004G023082P08LogY := by
  have hBridge1 : q11EdgeS004G023082P08LogDown = N3.frac (348452291241) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((348452291241 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (73574384297 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P08LogDown - (1 : Rat)) = N3.frac (73574384297) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((348452291241 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (623330198185 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P08LogDown + (1 : Rat)) = N3.frac (623330198185) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73574384297 : Int) * 274877906944 * (623330198185 : Int) = (73574384297 : Int) * 274877906944 * (623330198185 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P08LogDown - (1 : Rat)) / (q11EdgeS004G023082P08LogDown + (1 : Rat))) = N3.frac (73574384297) (623330198185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P08LogDown = ((q11EdgeS004G023082P08LogDown - (1 : Rat)) / (q11EdgeS004G023082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P08LogDown = N3.frac (73574384297) (623330198185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt23 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73574384297 : Int) * 623330198185 = (73574384297 : Int) * 623330198185 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P08LogDown = q11EdgeS004G023082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P08LogH0 : Rat := ((6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412 : Rat) / 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125)
def q11EdgeS004G023082P08LogH1 : Rat := ((5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743 : Rat) / 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125)
def q11EdgeS004G023082P08LogH2 : Rat := ((8211446241563959860004699728891968117618811340075464082415357488529027552 : Rat) / 40648286167581429444430548926606462004089383725699743387352245602484953125)
def q11EdgeS004G023082P08LogH3 : Rat := ((15109206895516110435398772715784475738156528682703 : Rat) / 104617877427306126169494627214691936189377316983125)
def q11EdgeS004G023082P08LogH4 : Rat := ((4322664605885008911894356 : Rat) / 38465513060965786352128275)
def q11EdgeS004G023082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P08LogP1 : Rat := ((5413190024682640184209 : Rat) / 388540535969351377294225)
def q11EdgeS004G023082P08LogP2 : Rat := ((29302626243323642646749359883128897452955681 : Rat) / 150963748091350831413412160482960946882218350625)
def q11EdgeS004G023082P08LogP3 : Rat := ((158620684077363289155274520020521024944130646971903080989353041329 : Rat) / 58655535595355598043911326012419137091038071754256483964433254837640625)
def q11EdgeS004G023082P08LogP4 : Rat := ((858643904755919454077088287672443417860595706468990395088692200790069107996562950173761 : Rat) / 22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625)
def q11EdgeS004G023082P08LogP5 : Rat := ((4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049 : Rat) / 8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625)
def q11EdgeS004G023082P08LogP6 : Rat := ((25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241 : Rat) / 3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625)
theorem q11EdgeS004G023082P08LogH6_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 6 0 = q11EdgeS004G023082P08LogH6 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P08LogH5_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 5 1 = q11EdgeS004G023082P08LogH5 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 388540535969351377294225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH6)) = q11EdgeS004G023082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 5 0 q11EdgeS004G023082P08LogH6 q11EdgeS004G023082P08LogH5 q11EdgeS004G023082P08LogH6_exact hBridge32
theorem q11EdgeS004G023082P08LogH4_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 4 2 = q11EdgeS004G023082P08LogH4 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH4 = N3.frac (4322664605885008911894356) (38465513060965786352128275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4273945895662865150236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (1 : Int) * (4273945895662865150236475 : Int) = (5413190024682640184209 : Int) * 388540535969351377294225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH5) = N3.frac (5413190024682640184209) (4273945895662865150236475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4273945895662865150236475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38465513060965786352128275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4273945895662865150236475 + (5413190024682640184209 : Int) * 9) * (38465513060965786352128275 : Int) = (4322664605885008911894356 : Int) * 9 * 4273945895662865150236475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH5)) = N3.frac (4322664605885008911894356) (38465513060965786352128275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38465513060965786352128275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38465513060965786352128275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4322664605885008911894356 : Int) * 38465513060965786352128275 = (4322664605885008911894356 : Int) * 38465513060965786352128275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH5)) = q11EdgeS004G023082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 4 1 q11EdgeS004G023082P08LogH5 q11EdgeS004G023082P08LogH4 q11EdgeS004G023082P08LogH5_exact hBridge32
theorem q11EdgeS004G023082P08LogH3_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 3 3 = q11EdgeS004G023082P08LogH3 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH3 = N3.frac (15109206895516110435398772715784475738156528682703) (104617877427306126169494627214691936189377316983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH4 = N3.frac (4322664605885008911894356) (38465513060965786352128275) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38465513060965786352128275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14945411061043732309927803887813133741339616711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (4322664605885008911894356 : Int) * (14945411061043732309927803887813133741339616711875 : Int) = (23399404924625446495852689710191713830987424404 : Int) * 388540535969351377294225 * 38465513060965786352128275 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH4) = N3.frac (23399404924625446495852689710191713830987424404) (14945411061043732309927803887813133741339616711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14945411061043732309927803887813133741339616711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104617877427306126169494627214691936189377316983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14945411061043732309927803887813133741339616711875 + (23399404924625446495852689710191713830987424404 : Int) * 7) * (104617877427306126169494627214691936189377316983125 : Int) = (15109206895516110435398772715784475738156528682703 : Int) * 7 * 14945411061043732309927803887813133741339616711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH4)) = N3.frac (15109206895516110435398772715784475738156528682703) (104617877427306126169494627214691936189377316983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104617877427306126169494627214691936189377316983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104617877427306126169494627214691936189377316983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15109206895516110435398772715784475738156528682703 : Int) * 104617877427306126169494627214691936189377316983125 = (15109206895516110435398772715784475738156528682703 : Int) * 104617877427306126169494627214691936189377316983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH4)) = q11EdgeS004G023082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 3 2 q11EdgeS004G023082P08LogH4 q11EdgeS004G023082P08LogH3 q11EdgeS004G023082P08LogH4_exact hBridge32
theorem q11EdgeS004G023082P08LogH2_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 2 4 = q11EdgeS004G023082P08LogH2 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH2 = N3.frac (8211446241563959860004699728891968117618811340075464082415357488529027552) (40648286167581429444430548926606462004089383725699743387352245602484953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH3 = N3.frac (15109206895516110435398772715784475738156528682703) (104617877427306126169494627214691936189377316983125) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104617877427306126169494627214691936189377316983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (15109206895516110435398772715784475738156528682703 : Int) * (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) = (81789008047673971118589943570675716800934594935515404944908368032036927 : Int) * 388540535969351377294225 * 104617877427306126169494627214691936189377316983125 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH3) = N3.frac (81789008047673971118589943570675716800934594935515404944908368032036927) (40648286167581429444430548926606462004089383725699743387352245602484953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40648286167581429444430548926606462004089383725699743387352245602484953125 + (81789008047673971118589943570675716800934594935515404944908368032036927 : Int) * 5) * (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) = (8211446241563959860004699728891968117618811340075464082415357488529027552 : Int) * 5 * 40648286167581429444430548926606462004089383725699743387352245602484953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH3)) = N3.frac (8211446241563959860004699728891968117618811340075464082415357488529027552) (40648286167581429444430548926606462004089383725699743387352245602484953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8211446241563959860004699728891968117618811340075464082415357488529027552 : Int) * 40648286167581429444430548926606462004089383725699743387352245602484953125 = (8211446241563959860004699728891968117618811340075464082415357488529027552 : Int) * 40648286167581429444430548926606462004089383725699743387352245602484953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH3)) = q11EdgeS004G023082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 2 3 q11EdgeS004G023082P08LogH3 q11EdgeS004G023082P08LogH2 q11EdgeS004G023082P08LogH3_exact hBridge32
theorem q11EdgeS004G023082P08LogH1_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 1 5 = q11EdgeS004G023082P08LogH1 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH1 = N3.frac (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743) (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH2 = N3.frac (8211446241563959860004699728891968117618811340075464082415357488529027552) (40648286167581429444430548926606462004089383725699743387352245602484953125) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40648286167581429444430548926606462004089383725699743387352245602484953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (8211446241563959860004699728891968117618811340075464082415357488529027552 : Int) * (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) = (44450118883051784847077399436642596462556753656106433929733859926480209172527584220540916326368 : Int) * 388540535969351377294225 * 40648286167581429444430548926606462004089383725699743387352245602484953125 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH2) = N3.frac (44450118883051784847077399436642596462556753656106433929733859926480209172527584220540916326368) (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 + (44450118883051784847077399436642596462556753656106433929733859926480209172527584220540916326368 : Int) * 3) * (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) = (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743 : Int) * 3 * 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH2)) = N3.frac (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743) (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743 : Int) * 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 = (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743 : Int) * 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH2)) = q11EdgeS004G023082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 1 4 q11EdgeS004G023082P08LogH2 q11EdgeS004G023082P08LogH1 q11EdgeS004G023082P08LogH2_exact hBridge32
theorem q11EdgeS004G023082P08LogH0_exact : hsum (q11EdgeS004G023082P08LogY ^ 2) 0 6 = q11EdgeS004G023082P08LogH0 := by
  have hBridge1 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt2 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge6 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge8 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P08LogH0 = N3.frac (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412) (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P08LogH1 = N3.frac (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743) (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125) := rfl
  have hInt19 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5413190024682640184209 : Int) * (5308952416812271929379961279280340644024385246755000291871796929130297433703234341183987069060743 : Int) * (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) = (28738368264202984544664383960950354480395756462656021992010314742457173285388496270537507006489544745612531606130407287 : Int) * 388540535969351377294225 * 15793506893787660433598651639531094142685485479296681573826189207611451673592120270890338458203125 := rfl
  have hBridge23 : ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH1) = N3.frac (28738368264202984544664383960950354480395756462656021992010314742457173285388496270537507006489544745612531606130407287) (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 + (28738368264202984544664383960950354480395756462656021992010314742457173285388496270537507006489544745612531606130407287 : Int) * 1) * (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) = (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412 : Int) * 1 * 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH1)) = N3.frac (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412) (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412 : Int) * 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 = (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412 : Int) * 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P08LogY ^ 2) * q11EdgeS004G023082P08LogH1)) = q11EdgeS004G023082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 0 5 q11EdgeS004G023082P08LogH1 q11EdgeS004G023082P08LogH0 q11EdgeS004G023082P08LogH1_exact hBridge32
theorem q11EdgeS004G023082P08LogP0_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P08LogP0 := by
  have hBridge1 : q11EdgeS004G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P08LogP1_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P08LogP1 := by
  have hBridge1 : q11EdgeS004G023082P08LogP1 = N3.frac (5413190024682640184209) (388540535969351377294225) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5413190024682640184209 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 1 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP0 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5413190024682640184209 : Int) * 388540535969351377294225 = (5413190024682640184209 : Int) * 388540535969351377294225 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP0 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 0 q11EdgeS004G023082P08LogP0 q11EdgeS004G023082P08LogP1 q11EdgeS004G023082P08LogP0_exact hBridge19
theorem q11EdgeS004G023082P08LogP2_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P08LogP2 := by
  have hBridge1 : q11EdgeS004G023082P08LogP2 = N3.frac (29302626243323642646749359883128897452955681) (150963748091350831413412160482960946882218350625) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP1 = N3.frac (5413190024682640184209) (388540535969351377294225) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150963748091350831413412160482960946882218350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5413190024682640184209 : Int) * (5413190024682640184209 : Int) * (150963748091350831413412160482960946882218350625 : Int) = (29302626243323642646749359883128897452955681 : Int) * 388540535969351377294225 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP1 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (29302626243323642646749359883128897452955681) (150963748091350831413412160482960946882218350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150963748091350831413412160482960946882218350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150963748091350831413412160482960946882218350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29302626243323642646749359883128897452955681 : Int) * 150963748091350831413412160482960946882218350625 = (29302626243323642646749359883128897452955681 : Int) * 150963748091350831413412160482960946882218350625 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP1 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 1 q11EdgeS004G023082P08LogP1 q11EdgeS004G023082P08LogP2 q11EdgeS004G023082P08LogP1_exact hBridge19
theorem q11EdgeS004G023082P08LogP3_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P08LogP3 := by
  have hBridge1 : q11EdgeS004G023082P08LogP3 = N3.frac (158620684077363289155274520020521024944130646971903080989353041329) (58655535595355598043911326012419137091038071754256483964433254837640625) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP2 = N3.frac (29302626243323642646749359883128897452955681) (150963748091350831413412160482960946882218350625) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (150963748091350831413412160482960946882218350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58655535595355598043911326012419137091038071754256483964433254837640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29302626243323642646749359883128897452955681 : Int) * (5413190024682640184209 : Int) * (58655535595355598043911326012419137091038071754256483964433254837640625 : Int) = (158620684077363289155274520020521024944130646971903080989353041329 : Int) * 150963748091350831413412160482960946882218350625 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP2 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (158620684077363289155274520020521024944130646971903080989353041329) (58655535595355598043911326012419137091038071754256483964433254837640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58655535595355598043911326012419137091038071754256483964433254837640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58655535595355598043911326012419137091038071754256483964433254837640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158620684077363289155274520020521024944130646971903080989353041329 : Int) * 58655535595355598043911326012419137091038071754256483964433254837640625 = (158620684077363289155274520020521024944130646971903080989353041329 : Int) * 58655535595355598043911326012419137091038071754256483964433254837640625 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP2 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 2 q11EdgeS004G023082P08LogP2 q11EdgeS004G023082P08LogP3 q11EdgeS004G023082P08LogP2_exact hBridge19
theorem q11EdgeS004G023082P08LogP4_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P08LogP4 := by
  have hBridge1 : q11EdgeS004G023082P08LogP4 = N3.frac (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761) (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP3 = N3.frac (158620684077363289155274520020521024944130646971903080989353041329) (58655535595355598043911326012419137091038071754256483964433254837640625) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (58655535595355598043911326012419137091038071754256483964433254837640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158620684077363289155274520020521024944130646971903080989353041329 : Int) * (5413190024682640184209 : Int) * (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 : Int) = (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761 : Int) * 58655535595355598043911326012419137091038071754256483964433254837640625 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP3 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761) (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761 : Int) * 22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 = (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761 : Int) * 22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP3 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 3 q11EdgeS004G023082P08LogP3 q11EdgeS004G023082P08LogP4 q11EdgeS004G023082P08LogP3_exact hBridge19
theorem q11EdgeS004G023082P08LogP5_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P08LogP5 := by
  have hBridge1 : q11EdgeS004G023082P08LogP5 = N3.frac (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049) (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP4 = N3.frac (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761) (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (858643904755919454077088287672443417860595706468990395088692200790069107996562950173761 : Int) * (5413190024682640184209 : Int) * (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 : Int) = (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049 : Int) * 22790053237788831794514648830492199340094495641120752631783822810406135171128600679495437890625 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP4 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049) (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049 : Int) * 8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 = (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049 : Int) * 8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP4 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 4 q11EdgeS004G023082P08LogP4 q11EdgeS004G023082P08LogP5 q11EdgeS004G023082P08LogP4_exact hBridge19
theorem q11EdgeS004G023082P08LogP6_exact : (q11EdgeS004G023082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P08LogP6 := by
  have hBridge1 : q11EdgeS004G023082P08LogP6 = N3.frac (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241) (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625) := rfl
  have hBridge2 : q11EdgeS004G023082P08LogP5 = N3.frac (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049) (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625) := rfl
  have hBridge3 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hInt4 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge8 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge10 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge9.trans hBridge8
  have hInt11 : (8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4648002619979294177070136353110063154050513259576657685792393312773003546517807579389226159005744697598340049 : Int) * (5413190024682640184209 : Int) * (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 : Int) = (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241 : Int) * 8854859499780524417125047671059138370177087857186883237836146886005179377350415385585905801560059903794864353994140625 * 388540535969351377294225 := rfl
  have hBridge15 : (q11EdgeS004G023082P08LogP5 * (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241) (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241 : Int) * 3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 = (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241 : Int) * 3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 := rfl
  have hBridge19 : (q11EdgeS004G023082P08LogP5 * (q11EdgeS004G023082P08LogY ^ 2)) = q11EdgeS004G023082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08LogY ^ 2) 5 q11EdgeS004G023082P08LogP5 q11EdgeS004G023082P08LogP6 q11EdgeS004G023082P08LogP5_exact hBridge19
def q11EdgeS004G023082P08LogPositive : QI := ⟨((260775899617 : Rat) / 1099511627776), ((260775899623 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P08LogPositive_exact : logPos q11EdgeS004G023082P08LogArgument q11EdgeS004G023082P08LogK = q11EdgeS004G023082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P08LogArgument q11EdgeS004G023082P08LogK q11EdgeS004G023082P08LogDown q11EdgeS004G023082P08LogUp q11EdgeS004G023082P08LogY q11EdgeS004G023082P08LogH0 q11EdgeS004G023082P08LogP6 q11EdgeS004G023082P08LogPositive
    q11EdgeS004G023082P08LogDown_exact q11EdgeS004G023082P08LogUp_exact q11EdgeS004G023082P08LogY_exact q11EdgeS004G023082P08LogH0_exact q11EdgeS004G023082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08LogDown = N3.frac (348452291241) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082P08LogUp = N3.frac (1393809164965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P08LogY = N3.frac (73574384297) (623330198185) := rfl
  have hBridge7 : q11EdgeS004G023082P08LogH0 = N3.frac (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412) (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125) := rfl
  have hBridge8 : q11EdgeS004G023082P08LogP6 = N3.frac (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241) (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (348452291241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348452291240 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (623330198185 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623330198184 rfl
  have hInt15 : (0 : Int) * 623330198185 ≤ (73574384297 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73574384297 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73574384297 : Int) * (6165156001612106405612322420004933245013117641493166105812460106744046481789226358481570227487611058075453528924069860412 : Int) * (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) = (453597556913565068214176367328111999204426376161288475968300905304568117267991352253244933309167208793310203159624320843227634750364 : Int) * 623330198185 * 6136417633347903421067658036043982890532721885030510083820449792001589308503837862211032720481121513329840997317939453125 := rfl
  have hBridge21 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0) = N3.frac (453597556913565068214176367328111999204426376161288475968300905304568117267991352253244933309167208793310203159624320843227634750364) (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (453597556913565068214176367328111999204426376161288475968300905304568117267991352253244933309167208793310203159624320843227634750364 : Int) * (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) = (907195113827130136428352734656223998408852752322576951936601810609136234535982704506489866618334417586620406319248641686455269500728 : Int) * 1 * 3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) = N3.frac (907195113827130136428352734656223998408852752322576951936601810609136234535982704506489866618334417586620406319248641686455269500728) (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2144550003836698715596039738819123433092983355448643942989842028966433249168487497832501138432037092875719891014063271962458013073270395693608638916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73574384297 : Int) * (25160521417170691690583931655776094183516014550352751764002716651772989587689158820698473523502812692623874196864227026941982086241 : Int) * (2144550003836698715596039738819123433092983355448643942989842028966433249168487497832501138432037092875719891014063271962458013073270395693608638916015625 : Int) = (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 623330198185 * 3440471855978027591469432761859033776748069739355466043390827041142534613022420252489280796438359217011051076763360697569214004329316650390625 := rfl
  have hBridge31 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) = N3.frac (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577) (2144550003836698715596039738819123433092983355448643942989842028966433249168487497832501138432037092875719891014063271962458013073270395693608638916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (623330198185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (73574384297 : Int) * (73574384297 : Int) * (388540535969351377294225 : Int) = (5413190024682640184209 : Int) * 623330198185 * 623330198185 := rfl
  have hBridge36 : (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) = N3.frac (5413190024682640184209) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082P08LogY ^ 2) = (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogY) := pow_two q11EdgeS004G023082P08LogY
  have hBridge38 : (q11EdgeS004G023082P08LogY ^ 2) = N3.frac (5413190024682640184209) (388540535969351377294225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 388540535969351377294225 - (5413190024682640184209 : Int) * 1) * (388540535969351377294225 : Int) = (383127345944668737110016 : Int) * 1 * 388540535969351377294225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2)) = N3.frac (383127345944668737110016) (388540535969351377294225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2144550003836698715596039738819123433092983355448643942989842028966433249168487497832501138432037092875719891014063271962458013073270395693608638916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (388540535969351377294225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2114671894312709027868875091534048680843644946923700733505391098715834123869454214242335397735096666849388816743484180733881490992816895662489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (383127345944668737110016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 388540535969351377294225 * (2114671894312709027868875091534048680843644946923700733505391098715834123869454214242335397735096666849388816743484180733881490992816895662489600000000000 : Int) = (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 2144550003836698715596039738819123433092983355448643942989842028966433249168487497832501138432037092875719891014063271962458013073270395693608638916015625 * (383127345944668737110016 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))) = N3.frac (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577) (2114671894312709027868875091534048680843644946923700733505391098715834123869454214242335397735096666849388816743484180733881490992816895662489600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2114671894312709027868875091534048680843644946923700733505391098715834123869454214242335397735096666849388816743484180733881490992816895662489600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * (1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 : Int) = (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 1 * 2114671894312709027868875091534048680843644946923700733505391098715834123869454214242335397735096666849388816743484180733881490992816895662489600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2)))) = N3.frac (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577) (1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G023082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G023082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G023082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G023082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1393809164965 : Int) * 274877906944 - (348452291241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1393809164964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348452291241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1393809164964 : Int) = (1 : Int) * 1099511627776 * (348452291241 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) / q11EdgeS004G023082P08LogDown) = N3.frac (1) (1393809164964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((907195113827130136428352734656223998408852752322576951936601810609136234535982704506489866618334417586620406319248641686455269500728 : Int) * 1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 - (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125) * (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Int) = (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123 : Int) * 3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 * 1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) = N3.frac (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123) (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123 : Int) * 1 + (0 : Int) * 9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000) * (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Int) = (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123 : Int) * 9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogK : Rat) * L2.lo)) = N3.frac (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123) (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((907195113827130136428352734656223998408852752322576951936601810609136234535982704506489866618334417586620406319248641686455269500728 : Int) * 1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 + (1851169871859815524888326803975253873243673697181497015196180525889547062329221751254736808979475602607518257437070871612083162735985130157577 : Int) * 3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125) * (16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000 : Int) = (3861902846856952689701472335855989190149673217594747794027192722830145188158382054532184374586959141888390682802166015669297487173949438674849762892516593 : Int) * 3825014419540677304508342787901103728532510692823554635319441930804192691504674360485109747951017181454956908132729252772236767578125 * 1057335947156354513934437545767024340421822473461850366752695549357917061934727107121167698867548333424694408371742090366940745496408447831244800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) = N3.frac (3861902846856952689701472335855989190149673217594747794027192722830145188158382054532184374586959141888390682802166015669297487173949438674849762892516593) (16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1393809164964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3861902846856952689701472335855989190149673217594747794027192722830145188158382054532184374586959141888390682802166015669297487173949438674849762892516593 : Int) * 1393809164964 + (1 : Int) * 16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000) * (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Int) = (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531 : Int) * 16282973586207859514590338204812174842496066091312495647991511460111922753794797449665982562560244334740293888924828191650887480644690096601169920000000000 * 1393809164964 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) / q11EdgeS004G023082P08LogDown)) = N3.frac (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531) (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531 : Int) * 1 + (0 : Int) * 5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000) * (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Int) = (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531 : Int) * 5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) / q11EdgeS004G023082P08LogDown)) + ((q11EdgeS004G023082P08LogK : Rat) * L2.hi)) = N3.frac (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531) (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (260775899617 : Int) * 9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 ≤ (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8090799217336590952043510184575483194301808940148658440326699855346724899438080892772085888288308706115375720040960255532362747816095282695326804054376448 rfl
  have hInt114 : (2145501581555520365360105565383015958104019665721579246752223674867834904422768891673580191471285137873234907912141362966797613515720709590323011602035123 : Int) * 1099511627776 < ((260775899617 : Int)+1) * 9046096436782144174772410113784541579164481161840275359995284144506623752108220805369990312533469074855718827180460106472715267024827831445094400000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955297219445553222728899929209058384862672221691616919668584289159898852670139912597904424245160368740343107139499850940352519208732548749767595945623551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogK : Rat) * L2.lo))) = N3.frac (260775899617) 1099511627776 := root129_rdn_cert (260775899617 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((260775899623 : Int)-1) * 5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 < (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2894415376152633459915059147545864212885701220982423400170671383925535419491931173821064058547358722272358559789805281210266436866453513637629446173229055 rfl
  have hInt118 : (1287300948956211681595579521105075570792573787789976860645733270645821127218607375828285409226032486955370623880255785991696341311110085307265014297505531 : Int) * 1099511627776 ≤ (260775899623 : Int) * 5427657862069286504863446068270724947498688697104165215997170486703974251264932483221994187520081444913431296308276063883629160214896698867056640000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2533242485916653044948386920724860734612987476121741815826499102778438831773001309400930128972722722641072736518470782673362723348443185229427193826770944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) / q11EdgeS004G023082P08LogDown)) + ((q11EdgeS004G023082P08LogK : Rat) * L2.hi))) = N3.frac (260775899623) 1099511627776 := root129_rup_cert (260775899623 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082P08LogPositive.lo = N3.frac (260775899617) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G023082P08LogPositive.hi = N3.frac (260775899623) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (260775899617 : Int) * 1099511627776 = (260775899617 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogK : Rat) * L2.lo))) = q11EdgeS004G023082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (260775899623 : Int) * 1099511627776 = (260775899623 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P08LogY * q11EdgeS004G023082P08LogP6) / ((1 : Rat) - (q11EdgeS004G023082P08LogY ^ 2))))) + ((q11EdgeS004G023082P08LogUp - q11EdgeS004G023082P08LogDown) / q11EdgeS004G023082P08LogDown)) + ((q11EdgeS004G023082P08LogK : Rat) * L2.hi))) = q11EdgeS004G023082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082P08LogValue : QI := ⟨((260775899617 : Rat) / 1099511627776), ((260775899623 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P08LogValue_exact : logI q11EdgeS004G023082P08LogArgument = q11EdgeS004G023082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P08LogArgument q11EdgeS004G023082P08LogK q11EdgeS004G023082P08LogPositive q11EdgeS004G023082P08LogValue q11EdgeS004G023082P08LogK_exact q11EdgeS004G023082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08LogArgument = N3.frac (169061270451271116258684902775467089138001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (169061270451271116258684902775467089138001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169061270451271116258684902775467089138000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P08LogPositive.lo = N3.frac (260775899617) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082P08LogPositive.hi = N3.frac (260775899623) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082P08LogValue.lo = N3.frac (260775899617) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082P08LogValue.hi = N3.frac (260775899623) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (260775899617 : Int) * 1099511627776 = (260775899617 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082P08LogPositive.lo = q11EdgeS004G023082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (260775899623 : Int) * 1099511627776 = (260775899623 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082P08LogPositive.hi = q11EdgeS004G023082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P08AtanMagnitude : Rat := ((287596763324832037751 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P08AtanReduced : Rat := ((287596763324832037751 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P08AtanRatio : Rat := ((268829142786828151004 : Rat) / 2038200837324496113253)
def q11EdgeS004G023082P08AtanDown : Rat := ((9063777075 : Rat) / 68719476736)
def q11EdgeS004G023082P08AtanUp : Rat := ((145020433201 : Rat) / 1099511627776)
def q11EdgeS004G023082P08AtanIndex : Nat := 3
theorem q11EdgeS004G023082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P08AtanArgument = q11EdgeS004G023082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P08AtanArgument = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (287596763324832037751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287596763324832037751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P08AtanMagnitude = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (287596763324832037751 : Int) * 293852636837500000000 = (287596763324832037751 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P08AtanArgument = q11EdgeS004G023082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P08AtanMagnitude = q11EdgeS004G023082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P08AtanMagnitude = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (287596763324832037751 : Int) * 1 ≤ (1 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6255873512667962249 rfl
  have hBridge6 : q11EdgeS004G023082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P08AtanReduced = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (287596763324832037751 : Int) * 293852636837500000000 = (287596763324832037751 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P08AtanMagnitude = q11EdgeS004G023082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P08AtanIndex_exact : atIdx q11EdgeS004G023082P08AtanReduced = q11EdgeS004G023082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P08AtanReduced = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt12 : (1 : Int) * 293852636837500000000 ≤ (287596763324832037751 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2006921469761156302008 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt24 : (3 : Int) * 293852636837500000000 ≤ (287596763324832037751 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1419216196086156302008 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt36 : (5 : Int) * 293852636837500000000 ≤ (287596763324832037751 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 831510922411156302008 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G023082P08AtanIndex]
theorem q11EdgeS004G023082P08AtanRatio_exact : (q11EdgeS004G023082P08AtanReduced - (q11EdgeS004G023082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P08AtanReduced * ((q11EdgeS004G023082P08AtanIndex : Rat) / 4)) = q11EdgeS004G023082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P08AtanReduced = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G023082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G023082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((287596763324832037751 : Int) * 4 - (3 : Int) * 293852636837500000000) * (293852636837500000000 : Int) = (67207285696707037751 : Int) * 293852636837500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082P08AtanReduced - ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (67207285696707037751) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175410547350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287596763324832037751 : Int) * (3 : Int) * (1175410547350000000000 : Int) = (862790289974496113253 : Int) * 293852636837500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082P08AtanReduced * ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (862790289974496113253) (1175410547350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175410547350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175410547350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1175410547350000000000 + (862790289974496113253 : Int) * 1) * (1175410547350000000000 : Int) = (2038200837324496113253 : Int) * 1 * 1175410547350000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P08AtanReduced * ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2038200837324496113253) (1175410547350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1175410547350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2038200837324496113253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2038200837324496113253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67207285696707037751 : Int) * 1175410547350000000000 * (2038200837324496113253 : Int) = (268829142786828151004 : Int) * 293852636837500000000 * (2038200837324496113253 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P08AtanReduced - ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P08AtanReduced * ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (268829142786828151004) (2038200837324496113253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P08AtanRatio = N3.frac (268829142786828151004) (2038200837324496113253) := rfl
  have hInt35 : (2038200837324496113253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2038200837324496113253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (268829142786828151004 : Int) * 2038200837324496113253 = (268829142786828151004 : Int) * 2038200837324496113253 := rfl
  have hBridge38 : ((q11EdgeS004G023082P08AtanReduced - ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P08AtanReduced * ((q11EdgeS004G023082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P08AtanDown_exact : rdn q11EdgeS004G023082P08AtanRatio = q11EdgeS004G023082P08AtanDown := by
  have hBridge1 : q11EdgeS004G023082P08AtanRatio = N3.frac (268829142786828151004) (2038200837324496113253) := rfl
  have hInt2 : 0 < (2038200837324496113253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (145020433200 : Int) * 2038200837324496113253 ≤ (268829142786828151004 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1770993966722047487504 rfl
  have hInt4 : (268829142786828151004 : Int) * 1099511627776 < ((145020433200 : Int)+1) * 2038200837324496113253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267206870602448625748 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P08AtanRatio) = N3.frac (145020433200) 1099511627776 := root129_rdn_cert (145020433200 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145020433200 : Int) * 68719476736 = (9063777075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P08AtanRatio) = q11EdgeS004G023082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P08AtanUp_exact : rup q11EdgeS004G023082P08AtanRatio = q11EdgeS004G023082P08AtanUp := by
  have hBridge1 : q11EdgeS004G023082P08AtanRatio = N3.frac (268829142786828151004) (2038200837324496113253) := rfl
  have hInt2 : 0 < (2038200837324496113253 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((145020433201 : Int)-1) * 2038200837324496113253 < (268829142786828151004 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1770993966722047487503 rfl
  have hInt4 : (268829142786828151004 : Int) * 1099511627776 ≤ (145020433201 : Int) * 2038200837324496113253 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267206870602448625749 rfl
  have hBridge5 : (rup q11EdgeS004G023082P08AtanRatio) = N3.frac (145020433201) 1099511627776 := root129_rup_cert (145020433201 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P08AtanUp = N3.frac (145020433201) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145020433201 : Int) * 1099511627776 = (145020433201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P08AtanRatio) = q11EdgeS004G023082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P08AtanH0 : Rat := ((179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777 : Rat) / (77 * 2 ^ 360))
def q11EdgeS004G023082P08AtanH1 : Rat := ((37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437 : Rat) / (231 * 2 ^ 288))
def q11EdgeS004G023082P08AtanH2 : Rat := ((8009627563929216343117910988531653157660677680253348286993853273397 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G023082P08AtanH3 : Rat := ((242036294071289769145916357352432722422248951 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G023082P08AtanH4 : Rat := ((51206662817778437350031 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G023082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P08AtanP1 : Rat := ((82152054865295555625 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G023082P08AtanP2 : Rat := ((6748960118590531172066406084377469140625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G023082P08AtanP3 : Rat := ((554440941946140916443042246626789733402241386018400634765625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G023082P08AtanP4 : Rat := ((45548462682325516581772667687294287485382842439556575676061986077124176025390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G023082P08AtanP5 : Rat := ((3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G023082P08AtanP6 : Rat := ((307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G023082P08AtanH6_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 6 0 = q11EdgeS004G023082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P08AtanH5_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 5 1 = q11EdgeS004G023082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-82152054865295555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH6)) = q11EdgeS004G023082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 5 0 q11EdgeS004G023082P08AtanH6 q11EdgeS004G023082P08AtanH5 q11EdgeS004G023082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e3e9ee51b67fdeb : q11EdgeS004G023082P08AtanH4 = N3.frac (51206662817778437350031) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanH4_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 4 2 = q11EdgeS004G023082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH4 = N3.frac (51206662817778437350031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8e3e9ee51b67fdeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82152054865295555625 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-82152054865295555625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH5) = N3.frac (-82152054865295555625) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-82152054865295555625 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51206662817778437350031 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH5)) = N3.frac (51206662817778437350031) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51206662817778437350031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51206662817778437350031 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH5)) = q11EdgeS004G023082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 4 1 q11EdgeS004G023082P08AtanH5 q11EdgeS004G023082P08AtanH4 q11EdgeS004G023082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b64e53c1f9cc737 : q11EdgeS004G023082P08AtanH3 = N3.frac (242036294071289769145916357352432722422248951) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanH3_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 3 3 = q11EdgeS004G023082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH3 = N3.frac (242036294071289769145916357352432722422248951) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6b64e53c1f9cc737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH4 = N3.frac (51206662817778437350031) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8e3e9ee51b67fdeb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-82152054865295555625 : Int) * (51206662817778437350031 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-467414730363869344425220520957036306219375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH4) = N3.frac (-467414730363869344425220520957036306219375) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-467414730363869344425220520957036306219375 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (242036294071289769145916357352432722422248951 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH4)) = N3.frac (242036294071289769145916357352432722422248951) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (242036294071289769145916357352432722422248951 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (242036294071289769145916357352432722422248951 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH4)) = q11EdgeS004G023082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 3 2 q11EdgeS004G023082P08AtanH4 q11EdgeS004G023082P08AtanH3 q11EdgeS004G023082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56394e7e7a841f42 : q11EdgeS004G023082P08AtanH2 = N3.frac (8009627563929216343117910988531653157660677680253348286993853273397) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanH2_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 2 4 = q11EdgeS004G023082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH2 = N3.frac (8009627563929216343117910988531653157660677680253348286993853273397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56394e7e7a841f42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH3 = N3.frac (242036294071289769145916357352432722422248951) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6b64e53c1f9cc737
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82152054865295555625 : Int) * (242036294071289769145916357352432722422248951 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-19883778909937406524355428622194026178848933117786655917618399375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH3) = N3.frac (-19883778909937406524355428622194026178848933117786655917618399375) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-19883778909937406524355428622194026178848933117786655917618399375 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8009627563929216343117910988531653157660677680253348286993853273397 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH3)) = N3.frac (8009627563929216343117910988531653157660677680253348286993853273397) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8009627563929216343117910988531653157660677680253348286993853273397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8009627563929216343117910988531653157660677680253348286993853273397 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH3)) = q11EdgeS004G023082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 2 3 q11EdgeS004G023082P08AtanH3 q11EdgeS004G023082P08AtanH2 q11EdgeS004G023082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a274febcfb4a9f8a : q11EdgeS004G023082P08AtanH1 = N3.frac (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437) (((231 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanH1_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 1 5 = q11EdgeS004G023082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH1 = N3.frac (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a274febcfb4a9f8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH2 = N3.frac (8009627563929216343117910988531653157660677680253348286993853273397) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_56394e7e7a841f42
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82152054865295555625 : Int) * (8009627563929216343117910988531653157660677680253348286993853273397 : Int) * (((77 * 2 ^ 288 : Nat) : Int) : Int) = (-131601472616499313295390323137217836925640065684509924140556725709035067320356429241625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH2) = N3.frac (-131601472616499313295390323137217836925640065684509924140556725709035067320356429241625) (((77 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 288 : Nat) : Int) + (-131601472616499313295390323137217836925640065684509924140556725709035067320356429241625 : Int) * 3) * (((231 * 2 ^ 288 : Nat) : Int) : Int) = (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437 : Int) * 3 * ((77 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH2)) = N3.frac (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437) (((231 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437 : Int) * ((231 * 2 ^ 288 : Nat) : Int) = (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437 : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH2)) = q11EdgeS004G023082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 1 4 q11EdgeS004G023082P08AtanH2 q11EdgeS004G023082P08AtanH1 q11EdgeS004G023082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ef94a2f57b5e2fd : q11EdgeS004G023082P08AtanH0 = N3.frac (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777) (((77 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanH0_exact : hsum (-q11EdgeS004G023082P08AtanDown ^ 2) 0 6 = q11EdgeS004G023082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge8 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (-82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P08AtanH0 = N3.frac (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7ef94a2f57b5e2fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P08AtanH1 = N3.frac (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437) (((231 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a274febcfb4a9f8a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-82152054865295555625 : Int) * (37899084785704073506078262137893551176958203414342244470494056043646176068004000628320437 : Int) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (-1037829230886549700672033686882072704628078205136149921012091207260795051926293167834637992710993214819269375 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((231 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH1) = N3.frac (-1037829230886549700672033686882072704628078205136149921012091207260795051926293167834637992710993214819269375) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 360 : Nat) : Int) + (-1037829230886549700672033686882072704628078205136149921012091207260795051926293167834637992710993214819269375 : Int) * 1) * (((77 * 2 ^ 360 : Nat) : Int) : Int) = (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777 : Int) * 1 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH1)) = N3.frac (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777) (((77 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777 : Int) * ((77 * 2 ^ 360 : Nat) : Int) = (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777 : Int) * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P08AtanDown ^ 2)) * q11EdgeS004G023082P08AtanH1)) = q11EdgeS004G023082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P08AtanDown ^ 2) 0 5 q11EdgeS004G023082P08AtanH1 q11EdgeS004G023082P08AtanH0 q11EdgeS004G023082P08AtanH1_exact hBridge33
theorem q11EdgeS004G023082P08AtanP0_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2b5b852deb92d99 : q11EdgeS004G023082P08AtanP1 = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP1_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP1 = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c2b5b852deb92d99
  have hBridge2 : q11EdgeS004G023082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP0 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82152054865295555625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (82152054865295555625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP0 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 0 q11EdgeS004G023082P08AtanP0 q11EdgeS004G023082P08AtanP1 q11EdgeS004G023082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06b418c10856ef7b : q11EdgeS004G023082P08AtanP2 = N3.frac (6748960118590531172066406084377469140625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP2_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP2 = N3.frac (6748960118590531172066406084377469140625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_06b418c10856ef7b
  have hBridge2 : q11EdgeS004G023082P08AtanP1 = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c2b5b852deb92d99
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82152054865295555625 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (6748960118590531172066406084377469140625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP1 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (6748960118590531172066406084377469140625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6748960118590531172066406084377469140625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (6748960118590531172066406084377469140625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP1 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 1 q11EdgeS004G023082P08AtanP1 q11EdgeS004G023082P08AtanP2 q11EdgeS004G023082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa341838daee6d4e : q11EdgeS004G023082P08AtanP3 = N3.frac (554440941946140916443042246626789733402241386018400634765625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP3_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP3 = N3.frac (554440941946140916443042246626789733402241386018400634765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fa341838daee6d4e
  have hBridge2 : q11EdgeS004G023082P08AtanP2 = N3.frac (6748960118590531172066406084377469140625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_06b418c10856ef7b
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6748960118590531172066406084377469140625 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (554440941946140916443042246626789733402241386018400634765625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP2 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (554440941946140916443042246626789733402241386018400634765625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554440941946140916443042246626789733402241386018400634765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (554440941946140916443042246626789733402241386018400634765625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP2 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 2 q11EdgeS004G023082P08AtanP2 q11EdgeS004G023082P08AtanP3 q11EdgeS004G023082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e5e51eb86538c69 : q11EdgeS004G023082P08AtanP4 = N3.frac (45548462682325516581772667687294287485382842439556575676061986077124176025390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP4_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP4 = N3.frac (45548462682325516581772667687294287485382842439556575676061986077124176025390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4e5e51eb86538c69
  have hBridge2 : q11EdgeS004G023082P08AtanP3 = N3.frac (554440941946140916443042246626789733402241386018400634765625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fa341838daee6d4e
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (554440941946140916443042246626789733402241386018400634765625 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (45548462682325516581772667687294287485382842439556575676061986077124176025390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP3 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (45548462682325516581772667687294287485382842439556575676061986077124176025390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45548462682325516581772667687294287485382842439556575676061986077124176025390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (45548462682325516581772667687294287485382842439556575676061986077124176025390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP3 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 3 q11EdgeS004G023082P08AtanP3 q11EdgeS004G023082P08AtanP4 q11EdgeS004G023082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_744ffc639ea89726 : q11EdgeS004G023082P08AtanP5 = N3.frac (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP5_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP5 = N3.frac (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_744ffc639ea89726
  have hBridge2 : q11EdgeS004G023082P08AtanP4 = N3.frac (45548462682325516581772667687294287485382842439556575676061986077124176025390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4e5e51eb86538c69
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45548462682325516581772667687294287485382842439556575676061986077124176025390625 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP4 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP4 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 4 q11EdgeS004G023082P08AtanP4 q11EdgeS004G023082P08AtanP5 q11EdgeS004G023082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9422808afe4eddf7 : q11EdgeS004G023082P08AtanP6 = N3.frac (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanP6_exact : (q11EdgeS004G023082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P08AtanP6 = N3.frac (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9422808afe4eddf7
  have hBridge2 : q11EdgeS004G023082P08AtanP5 = N3.frac (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_744ffc639ea89726
  have hBridge3 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9063777075 : Int) * (9063777075 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (82152054865295555625 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P08AtanDown ^ 2) = (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanDown) := pow_two q11EdgeS004G023082P08AtanDown
  have hBridge10 : (q11EdgeS004G023082P08AtanDown ^ 2) = N3.frac (82152054865295555625) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3741899805308273008371119349310786653306489725320774255572868415795569728089573992104434967041015625 : Int) * (82152054865295555625 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P08AtanP5 * (q11EdgeS004G023082P08AtanDown ^ 2)) = N3.frac (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P08AtanP5 * (q11EdgeS004G023082P08AtanDown ^ 2)) = q11EdgeS004G023082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P08AtanDown ^ 2) 5 q11EdgeS004G023082P08AtanP5 q11EdgeS004G023082P08AtanP6 q11EdgeS004G023082P08AtanP5_exact hBridge19
def q11EdgeS004G023082P08AtanSeries : QI := ⟨((100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825 : Rat) / (1001 * 2 ^ 468)), ((100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031 : Rat) / (1001 * 2 ^ 468))⟩
def q11EdgeS004G023082P08AtanShifted : QI := ⟨((281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Rat) / (477313995361328125 * 2 ^ 468)), ((281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G023082P08AtanPositive : QI := ⟨((281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Rat) / (477313995361328125 * 2 ^ 468)), ((281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G023082P08AtanValue : QI := ⟨((851725111561 : Rat) / 1099511627776), ((212931277891 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4e8247815c8151c2 : q11EdgeS004G023082P08AtanSeries.lo = N3.frac (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_976d0938e7f7d88c : q11EdgeS004G023082P08AtanSeries.hi = N3.frac (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031) (((1001 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanSeries_exact : atser q11EdgeS004G023082P08AtanRatio = q11EdgeS004G023082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P08AtanRatio q11EdgeS004G023082P08AtanDown q11EdgeS004G023082P08AtanUp q11EdgeS004G023082P08AtanH0 q11EdgeS004G023082P08AtanP6 q11EdgeS004G023082P08AtanSeries
    q11EdgeS004G023082P08AtanDown_exact q11EdgeS004G023082P08AtanUp_exact q11EdgeS004G023082P08AtanH0_exact q11EdgeS004G023082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08AtanDown = N3.frac (9063777075) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G023082P08AtanUp = N3.frac (145020433201) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P08AtanH0 = N3.frac (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777) (((77 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7ef94a2f57b5e2fd
  have hBridge7 : q11EdgeS004G023082P08AtanP6 = N3.frac (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_9422808afe4eddf7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (9063777075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9063777075 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (9063777075 : Int) * (179799949642698608846817972265896878403299478060804480123449313600719299881898556978870184882916196918639723777 : Int) * (((77 * 2 ^ 396 : Nat) : Int) : Int) = (1629666661657646092000180923721621930785888413606985103000213058538685293779602348220664841142787384777352368554305012275 : Int) * 68719476736 * ((77 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) = N3.frac (1629666661657646092000180923721621930785888413606985103000213058538685293779602348220664841142787384777352368554305012275) (((77 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9063777075 : Int) * (307404758106124001957748066012702601489979620443670684255425077860453025783621033717057212319398153672277927398681640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) = N3.frac (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat)) = N3.frac (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1629666661657646092000180923721621930785888413606985103000213058538685293779602348220664841142787384777352368554305012275 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) - ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat))) = N3.frac (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1629666661657646092000180923721621930785888413606985103000213058538685293779602348220664841142787384777352368554305012275 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (2786248199268207146051892039351520498177738125994543676803885265091664184211968235892465197483968563052119741384685039520263671875 : Int) * ((77 * 2 ^ 396 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (100046481876622286700779544816298091048329494332468997723703330010377001605739843548313314073930343460035913697978419961245886441941591918273575 : Int) * ((77 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) + ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat))) = N3.frac (100046481876622286700779544816298091048329494332468997723703330010377001605739843548313314073930343460035913697978419961245886441941591918273575) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((145020433201 : Int) * 68719476736 - (9063777075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G023082P08AtanUp - q11EdgeS004G023082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((100046481876622286700779544816298091048329494332468997723703330010377001605739843548313314073930343460035913697978419961245886441941591918273575 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 468 : Nat) : Int)) * (((1001 * 2 ^ 468 : Nat) : Int) : Int) = (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) + ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P08AtanUp - q11EdgeS004G023082P08AtanDown)) = N3.frac (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031) (((1001 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P08AtanSeries.lo = N3.frac (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e8247815c8151c2
  have hBridge52 : q11EdgeS004G023082P08AtanSeries.hi = N3.frac (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_976d0938e7f7d88c
  have hInt53 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) - ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat))) = q11EdgeS004G023082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) = (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanH0) + ((q11EdgeS004G023082P08AtanDown * q11EdgeS004G023082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P08AtanUp - q11EdgeS004G023082P08AtanDown)) = q11EdgeS004G023082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8444009a5f699ca9 : q11EdgeS004G023082P08AtanShifted.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_997089df81ac48a6 : q11EdgeS004G023082P08AtanShifted.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanShifted_exact : atanS q11EdgeS004G023082P08AtanReduced = q11EdgeS004G023082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P08AtanReduced q11EdgeS004G023082P08AtanRatio q11EdgeS004G023082P08AtanIndex q11EdgeS004G023082P08AtanSeries q11EdgeS004G023082P08AtanShifted
    q11EdgeS004G023082P08AtanIndex_exact q11EdgeS004G023082P08AtanRatio_exact q11EdgeS004G023082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P08AtanSeries.lo = N3.frac (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e8247815c8151c2
  have hBridge9 : q11EdgeS004G023082P08AtanSeries.hi = N3.frac (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031) (((1001 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_976d0938e7f7d88c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (100046481876193204478092240915806099674269360175749626052300170284149203274915727263944670965602903819623382539268393521072644945855471312804825 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G023082P08AtanSeries.lo) = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 468 : Nat) : Int) + (100046481877316147291733278734907589197911301029253966101816128108313414120788652530591671886096097055163474627397292111788977685791792701269031 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G023082P08AtanSeries.hi) = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P08AtanShifted.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8444009a5f699ca9
  have hBridge21 : q11EdgeS004G023082P08AtanShifted.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_997089df81ac48a6
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G023082P08AtanSeries.lo) = q11EdgeS004G023082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G023082P08AtanSeries.hi) = q11EdgeS004G023082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_003e975a31de7b00 : q11EdgeS004G023082P08AtanPositive.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2791cde9fcfb880b : q11EdgeS004G023082P08AtanPositive.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G023082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P08AtanPositive_exact : atanP q11EdgeS004G023082P08AtanMagnitude = q11EdgeS004G023082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P08AtanMagnitude q11EdgeS004G023082P08AtanReduced q11EdgeS004G023082P08AtanShifted q11EdgeS004G023082P08AtanPositive
    q11EdgeS004G023082P08AtanReduced_exact q11EdgeS004G023082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08AtanMagnitude = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hInt5 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (287596763324832037751 : Int) * 1 ≤ (1 : Int) * 293852636837500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6255873512667962249 rfl
  have hBridge8 : q11EdgeS004G023082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P08AtanShifted.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8444009a5f699ca9
  have hBridge10 : q11EdgeS004G023082P08AtanShifted.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_997089df81ac48a6
  have hBridge11 : q11EdgeS004G023082P08AtanPositive.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_003e975a31de7b00
  have hBridge12 : q11EdgeS004G023082P08AtanPositive.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2791cde9fcfb880b
  have hInt13 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G023082P08AtanShifted.lo = q11EdgeS004G023082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G023082P08AtanShifted.hi = q11EdgeS004G023082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G023082P08AtanValue_exact : atanI q11EdgeS004G023082P08AtanArgument = q11EdgeS004G023082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P08AtanArgument q11EdgeS004G023082P08AtanMagnitude q11EdgeS004G023082P08AtanPositive q11EdgeS004G023082P08AtanValue
    q11EdgeS004G023082P08AtanMagnitude_exact q11EdgeS004G023082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08AtanArgument = N3.frac (287596763324832037751) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (287596763324832037751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287596763324832037751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P08AtanPositive.lo = N3.frac (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_003e975a31de7b00
  have hBridge10 : q11EdgeS004G023082P08AtanPositive.hi = N3.frac (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2791cde9fcfb880b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (851725111561 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297394435210690278050210117207651180248112186812899420471688771297357484403800592286236682456623357720178773230185578526592581893504457592823610708261607571456 rfl
  have hInt13 : (281800503367623159449858503894334234266471128814120688147931698115081391784195996433507927505986542656449392120977979901398751738840419805200384220916770219181 : Int) * 1099511627776 < ((851725111561 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66388346299260970669726448640295089195885314211103268699197073392552479296955068338521938425615306842982868833750643529141486221617177735176389291738392428543 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P08AtanPositive.lo) = N3.frac (851725111561) 1099511627776 := root129_rdn_cert (851725111561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((851725111564 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158574314469003614966306177505405817421139433068472920668700281495843862124991719791753665141764409668098572712564099001582101556730780492659460127985955241983 rfl
  have hInt17 : (281800503368158620310303500540695893700216252325647507503120533293185649431459059319560123522626328599829092724190969313030477195037199706905569544830231698259 : Int) * 1099511627776 ≤ (851725111564 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205208467040947633753630388342540452022858067955529768502185563194066101575763940833004955740474254895063069351372123054151966558390854835340539872014044758016 rfl
  have hBridge18 : (rup q11EdgeS004G023082P08AtanPositive.hi) = N3.frac (851725111564) 1099511627776 := root129_rup_cert (851725111564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P08AtanValue.lo = N3.frac (851725111561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082P08AtanValue.hi = N3.frac (212931277891) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (851725111561 : Int) * 1099511627776 = (851725111561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P08AtanPositive.lo) = q11EdgeS004G023082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (851725111564 : Int) * 274877906944 = (212931277891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P08AtanPositive.hi) = q11EdgeS004G023082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P08 : EV := ⟨⟨((-77863765959 : Rat) / 1099511627776), ((-77863765953 : Rat) / 1099511627776)⟩, ⟨((260775899617 : Rat) / 2199023255552), ((260775899623 : Rat) / 2199023255552)⟩, ⟨((851725111561 : Rat) / 1099511627776), ((212931277891 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G023082P08AtU_exact : edge q11EdgeS004G023082P08U q11EdgeS004G023082Y = q11EdgeS004G023082P08 := by
  refine q11Edge082_exact q11EdgeS004G023082P08U q11EdgeS004G023082Y q11EdgeS004G023082P08LogArgument q11EdgeS004G023082P08AtanArgument q11EdgeS004G023082P08LogValue q11EdgeS004G023082P08AtanValue q11EdgeS004G023082P08
    q11EdgeS004G023082P08LogArgument_exact q11EdgeS004G023082P08AtanArgument_exact q11EdgeS004G023082P08LogValue_exact q11EdgeS004G023082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P08U = N3.frac (287596763324832037751) (365191213166096245000) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (365191213166096245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365191213166096244999 rfl
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (287596763324832037751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287596763324832037751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P08LogValue.lo = N3.frac (260775899617) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082P08LogValue.hi = N3.frac (260775899623) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (260775899617 : Int) * (2199023255552 : Int) = (260775899617 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) = N3.frac (260775899617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (260775899623 : Int) * (2199023255552 : Int) = (260775899623 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) = N3.frac (260775899623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P08AtanValue.lo = N3.frac (851725111561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082P08AtanValue.hi = N3.frac (212931277891) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((260775899617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1938247355935 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1938247355935) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (287596763324832037751 : Int) * (-1938247355935 : Int) * (160612794095098673998172520448000 : Int) = (-111486733217963935339770770780437 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) - (1 : Rat))) = N3.frac (-111486733217963935339770770780437) (160612794095098673998172520448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (851725111561 : Int) * (2509574907735916781221445632 : Int) = (1564260436830710660802109375 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.lo) = N3.frac (1564260436830710660802109375) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (160612794095098673998172520448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-111486733217963935339770770780437 : Int) * 2509574907735916781221445632 + (1564260436830710660802109375 : Int) * 160612794095098673998172520448000) * (160612794095098673998172520448000 : Int) = (-11374065260798453048435770780437 : Int) * 160612794095098673998172520448000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.lo)) = N3.frac (-11374065260798453048435770780437) (160612794095098673998172520448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((260775899623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1938247355929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1938247355929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (287596763324832037751 : Int) * (-1938247355929 : Int) * (803063970475493369990862602240000 : Int) = (-557433666088094096118904861675679 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) - (1 : Rat))) = N3.frac (-557433666088094096118904861675679) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (212931277891 : Int) * (627393726933979195305361408 : Int) = (391065109209055099435703125 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.hi) = N3.frac (391065109209055099435703125) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-557433666088094096118904861675679 : Int) * 627393726933979195305361408 + (391065109209055099435703125 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (-56870326300503568841204861675679 : Int) * 803063970475493369990862602240000 * 627393726933979195305361408 := rfl
  have hBridge77 : ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.hi)) = N3.frac (-56870326300503568841204861675679) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (160612794095098673998172520448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-77863765959 : Int) * 160612794095098673998172520448000 ≤ (-11374065260798453048435770780437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110859268456620224484710063013888 rfl
  have hInt80 : (-11374065260798453048435770780437 : Int) * 1099511627776 < ((-77863765959 : Int)+1) * 160612794095098673998172520448000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49753525638478449513462457434111 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.lo))) = N3.frac (-77863765959) 1099511627776 := root129_rdn_cert (-77863765959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-77863765953 : Int)-1) * 803063970475493369990862602240000 < (-56870326300503568841204861675679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374838748556821257276019856900095 rfl
  have hInt84 : (-56870326300503568841204861675679 : Int) * 1099511627776 ≤ (-77863765953 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428225221918672112714842745339904 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.hi))) = N3.frac (-77863765953) 1099511627776 := root129_rup_cert (-77863765953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P08.g.lo = N3.frac (-77863765959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-77863765959 : Int) * 1099511627776 = (-77863765959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.lo))) = q11EdgeS004G023082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P08.g.hi = N3.frac (-77863765953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-77863765953 : Int) * 1099511627776 = (-77863765953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P08AtanValue.hi))) = q11EdgeS004G023082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P08.l.lo = N3.frac (260775899617) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (260775899617 : Int) * 2199023255552 = (260775899617 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.lo) = q11EdgeS004G023082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P08.l.hi = N3.frac (260775899623) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (260775899623 : Int) * 2199023255552 = (260775899623 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P08LogValue.hi) = q11EdgeS004G023082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P08.a.lo = N3.frac (851725111561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851725111561 : Int) * 1099511627776 = (851725111561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082P08AtanValue.lo = q11EdgeS004G023082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P08.a.hi = N3.frac (212931277891) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212931277891 : Int) * 274877906944 = (212931277891 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G023082P08AtanValue.hi = q11EdgeS004G023082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P08_exact : edge (q11EdgeS004G023082X - pinnedEdge 8) q11EdgeS004G023082Y = q11EdgeS004G023082P08 := by
  rw [q11EdgeS004G023082P08U_exact]
  exact q11EdgeS004G023082P08AtU_exact

end Li2Lean.P0.Q11Data
end
