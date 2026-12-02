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
def q11EdgeS004G023082P06U : Rat := ((378894566616356099001 : Rat) / 365191213166096245000)
def q11EdgeS004G023082P06LogArgument : Rat := ((229910464787747971646174947907730513198001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082P06AtanArgument : Rat := ((378894566616356099001 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082P06U_exact : q11EdgeS004G023082X - pinnedEdge 6 = q11EdgeS004G023082P06U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (32 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (378894566616356099001 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 6) = N3.frac (378894566616356099001) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P06U = N3.frac (378894566616356099001) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (378894566616356099001 : Int) * 365191213166096245000 = (378894566616356099001 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 6) = q11EdgeS004G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P06LogArgument_exact : q11EdgeS004G023082P06U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P06LogArgument := by
  have hBridge1 : q11EdgeS004G023082P06U = N3.frac (378894566616356099001) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (378894566616356099001 : Int) * (378894566616356099001 : Int) * (133364622173725147400178332603100025000000 : Int) = (143561092611396309644768697907730513198001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082P06U * q11EdgeS004G023082P06U) = N3.frac (143561092611396309644768697907730513198001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06U ^ 2) = (q11EdgeS004G023082P06U * q11EdgeS004G023082P06U) := pow_two q11EdgeS004G023082P06U
  have hBridge8 : (q11EdgeS004G023082P06U ^ 2) = N3.frac (143561092611396309644768697907730513198001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((143561092611396309644768697907730513198001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P06U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P06LogArgument = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 = (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P06U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P06AtanArgument_exact : q11EdgeS004G023082P06U / q11EdgeS004G023082Y = q11EdgeS004G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P06U = N3.frac (378894566616356099001) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (378894566616356099001 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (378894566616356099001 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P06U / q11EdgeS004G023082Y) = N3.frac (378894566616356099001) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P06AtanArgument = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (378894566616356099001 : Int) * 293852636837500000000 = (378894566616356099001 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P06U / q11EdgeS004G023082Y) = q11EdgeS004G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P06LogK : Int := 1
def q11EdgeS004G023082P06LogDown : Rat := ((947737208193 : Rat) / 1099511627776)
def q11EdgeS004G023082P06LogUp : Rat := ((473868604097 : Rat) / 549755813888)
def q11EdgeS004G023082P06LogY : Rat := ((-151774419583 : Rat) / 2047248835969)
theorem q11EdgeS004G023082P06LogK_exact : logRed q11EdgeS004G023082P06LogArgument = q11EdgeS004G023082P06LogK := by
  have hBridge1 : q11EdgeS004G023082P06LogArgument = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-59488737564627078933307405329735434197999 : Int) * 229910464787747971646174947907730513198001 + (102554058791570339222314996859942404242005 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P06LogArgument.num = (229910464787747971646174947907730513198001 : Int) ∧ q11EdgeS004G023082P06LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-59488737564627078933307405329735434197999) (102554058791570339222314996859942404242005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 229910464787747971646174947907730513198001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (229910464787747971646174947907730513198001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 229910464787747971646174947907730513198001 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 133364622173725147400178332603100025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (133364622173725147400178332603100025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 133364622173725147400178332603100025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (266729244347450294800356665206200050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229910464787747971646174947907730513198001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P06LogArgument / pow2z (1 : Int)) = N3.frac (229910464787747971646174947907730513198001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (266729244347450294800356665206200050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266729244347450294800356665206200049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (229910464787747971646174947907730513198001 : Int) * 3 ≤ (4 : Int) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377185583026557264262901817101608660405997 rfl
  have hBridge42 : (q11EdgeS004G023082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (266729244347450294800356665206200050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266729244347450294800356665206200049999999 rfl
  have hInt45 : (2 : Int) * 266729244347450294800356665206200050000000 ≤ (229910464787747971646174947907730513198001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156272905668343325337811513310791439594003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 229910464787747971646174947907730513198001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G023082P06LogDown_exact : rdn (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK) = q11EdgeS004G023082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogArgument = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266729244347450294800356665206200050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229910464787747971646174947907730513198001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK) = N3.frac (229910464787747971646174947907730513198001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (266729244347450294800356665206200050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (947737208193 : Int) * 266729244347450294800356665206200050000000 ≤ (229910464787747971646174947907730513198001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232434174003261114917165959020921249275776 rfl
  have hInt18 : (229910464787747971646174947907730513198001 : Int) * 1099511627776 < ((947737208193 : Int)+1) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34295070344189179883190706185278800724223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK)) = N3.frac (947737208193) 1099511627776 := root129_rdn_cert (947737208193 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P06LogDown = N3.frac (947737208193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (947737208193 : Int) * 1099511627776 = (947737208193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK)) = q11EdgeS004G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P06LogUp_exact : rup (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK) = q11EdgeS004G023082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogArgument = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266729244347450294800356665206200050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (229910464787747971646174947907730513198001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (229910464787747971646174947907730513198001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK) = N3.frac (229910464787747971646174947907730513198001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (266729244347450294800356665206200050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((947737208194 : Int)-1) * 266729244347450294800356665206200050000000 < (229910464787747971646174947907730513198001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232434174003261114917165959020921249275775 rfl
  have hInt18 : (229910464787747971646174947907730513198001 : Int) * 1099511627776 ≤ (947737208194 : Int) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34295070344189179883190706185278800724224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK)) = N3.frac (947737208194) 1099511627776 := root129_rup_cert (947737208194 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P06LogUp = N3.frac (473868604097) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (947737208194 : Int) * 549755813888 = (473868604097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P06LogArgument / pow2z q11EdgeS004G023082P06LogK)) = q11EdgeS004G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P06LogY_exact : logCoordinate q11EdgeS004G023082P06LogDown = q11EdgeS004G023082P06LogY := by
  have hBridge1 : q11EdgeS004G023082P06LogDown = N3.frac (947737208193) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((947737208193 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-151774419583 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P06LogDown - (1 : Rat)) = N3.frac (-151774419583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((947737208193 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2047248835969 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P06LogDown + (1 : Rat)) = N3.frac (2047248835969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151774419583 : Int) * 1099511627776 * (2047248835969 : Int) = (-151774419583 : Int) * 1099511627776 * (2047248835969 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P06LogDown - (1 : Rat)) / (q11EdgeS004G023082P06LogDown + (1 : Rat))) = N3.frac (-151774419583) (2047248835969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P06LogDown = ((q11EdgeS004G023082P06LogDown - (1 : Rat)) / (q11EdgeS004G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P06LogDown = N3.frac (-151774419583) (2047248835969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt23 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151774419583 : Int) * 2047248835969 = (-151774419583 : Int) * 2047248835969 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P06LogDown = q11EdgeS004G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P06LogH0 : Rat := ((4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628 : Rat) / 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465)
def q11EdgeS004G023082P06LogH1 : Rat := ((357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467 : Rat) / 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065)
def q11EdgeS004G023082P06LogH2 : Rat := ((51223109432147034163350021889616458828704536798181771733504831045597906823008 : Rat) / 255109737609399253192731029133997178457642042259409095882847759129891673814665)
def q11EdgeS004G023082P06LogH3 : Rat := ((1746540196454574447287153368992177384189698063633135 : Rat) / 12173508575695042459028714138977730495421048366928053)
def q11EdgeS004G023082P06LogH4 : Rat := ((46310825030098488954903572 : Rat) / 414931551841266121348727139)
def q11EdgeS004G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P06LogP1 : Rat := ((23035474439756533893889 : Rat) / 4191227796376425468168961)
def q11EdgeS004G023082P06LogP2 : Rat := ((530633082664676599071406739139144852711544321 : Rat) / 17566390441118387386765821268366133471026043819521)
def q11EdgeS004G023082P06LogP3 : Rat := ((12223384812611373718365472486782501140877052361818586924268734554369 : Rat) / 73624743898816523287945462953534539237414730810796275868065731350618087681)
def q11EdgeS004G023082P06LogP4 : Rat := ((281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041 : Rat) / 308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441)
def q11EdgeS004G023082P06LogP5 : Rat := ((6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449 : Rat) / 1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801)
def q11EdgeS004G023082P06LogP6 : Rat := ((149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161 : Rat) / 5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761)
theorem q11EdgeS004G023082P06LogH6_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 6 0 = q11EdgeS004G023082P06LogH6 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P06LogH5_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 5 1 = q11EdgeS004G023082P06LogH5 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4191227796376425468168961 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH6)) = q11EdgeS004G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 5 0 q11EdgeS004G023082P06LogH6 q11EdgeS004G023082P06LogH5 q11EdgeS004G023082P06LogH6_exact hBridge32
theorem q11EdgeS004G023082P06LogH4_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 4 2 = q11EdgeS004G023082P06LogH4 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH4 = N3.frac (46310825030098488954903572) (414931551841266121348727139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46103505760140680149858571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (1 : Int) * (46103505760140680149858571 : Int) = (23035474439756533893889 : Int) * 4191227796376425468168961 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH5) = N3.frac (23035474439756533893889) (46103505760140680149858571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46103505760140680149858571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (414931551841266121348727139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46103505760140680149858571 + (23035474439756533893889 : Int) * 9) * (414931551841266121348727139 : Int) = (46310825030098488954903572 : Int) * 9 * 46103505760140680149858571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH5)) = N3.frac (46310825030098488954903572) (414931551841266121348727139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (414931551841266121348727139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414931551841266121348727139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46310825030098488954903572 : Int) * 414931551841266121348727139 = (46310825030098488954903572 : Int) * 414931551841266121348727139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH5)) = q11EdgeS004G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 4 1 q11EdgeS004G023082P06LogH5 q11EdgeS004G023082P06LogH4 q11EdgeS004G023082P06LogH5_exact hBridge32
theorem q11EdgeS004G023082P06LogH3_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 3 3 = q11EdgeS004G023082P06LogH3 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH3 = N3.frac (1746540196454574447287153368992177384189698063633135) (12173508575695042459028714138977730495421048366928053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH4 = N3.frac (46310825030098488954903572) (414931551841266121348727139) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (414931551841266121348727139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1739072653670720351289816305568247213631578338132579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (46310825030098488954903572 : Int) * (1739072653670720351289816305568247213631578338132579 : Int) = (1066791826264870856762437631990024365445675071508 : Int) * 4191227796376425468168961 * 414931551841266121348727139 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH4) = N3.frac (1066791826264870856762437631990024365445675071508) (1739072653670720351289816305568247213631578338132579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1739072653670720351289816305568247213631578338132579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12173508575695042459028714138977730495421048366928053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1739072653670720351289816305568247213631578338132579 + (1066791826264870856762437631990024365445675071508 : Int) * 7) * (12173508575695042459028714138977730495421048366928053 : Int) = (1746540196454574447287153368992177384189698063633135 : Int) * 7 * 1739072653670720351289816305568247213631578338132579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH4)) = N3.frac (1746540196454574447287153368992177384189698063633135) (12173508575695042459028714138977730495421048366928053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12173508575695042459028714138977730495421048366928053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12173508575695042459028714138977730495421048366928053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1746540196454574447287153368992177384189698063633135 : Int) * 12173508575695042459028714138977730495421048366928053 = (1746540196454574447287153368992177384189698063633135 : Int) * 12173508575695042459028714138977730495421048366928053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH4)) = q11EdgeS004G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 3 2 q11EdgeS004G023082P06LogH4 q11EdgeS004G023082P06LogH3 q11EdgeS004G023082P06LogH4_exact hBridge32
theorem q11EdgeS004G023082P06LogH2_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 2 4 = q11EdgeS004G023082P06LogH2 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH2 = N3.frac (51223109432147034163350021889616458828704536798181771733504831045597906823008) (255109737609399253192731029133997178457642042259409095882847759129891673814665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH3 = N3.frac (1746540196454574447287153368992177384189698063633135) (12173508575695042459028714138977730495421048366928053) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12173508575695042459028714138977730495421048366928053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51021947521879850638546205826799435691528408451881819176569551825978334762933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (1746540196454574447287153368992177384189698063633135 : Int) * (51021947521879850638546205826799435691528408451881819176569551825978334762933 : Int) = (40232382053436704960763212563404627435225669259990511387055843923914412015 : Int) * 4191227796376425468168961 * 12173508575695042459028714138977730495421048366928053 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH3) = N3.frac (40232382053436704960763212563404627435225669259990511387055843923914412015) (51021947521879850638546205826799435691528408451881819176569551825978334762933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51021947521879850638546205826799435691528408451881819176569551825978334762933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255109737609399253192731029133997178457642042259409095882847759129891673814665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51021947521879850638546205826799435691528408451881819176569551825978334762933 + (40232382053436704960763212563404627435225669259990511387055843923914412015 : Int) * 5) * (255109737609399253192731029133997178457642042259409095882847759129891673814665 : Int) = (51223109432147034163350021889616458828704536798181771733504831045597906823008 : Int) * 5 * 51021947521879850638546205826799435691528408451881819176569551825978334762933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH3)) = N3.frac (51223109432147034163350021889616458828704536798181771733504831045597906823008) (255109737609399253192731029133997178457642042259409095882847759129891673814665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255109737609399253192731029133997178457642042259409095882847759129891673814665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255109737609399253192731029133997178457642042259409095882847759129891673814665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51223109432147034163350021889616458828704536798181771733504831045597906823008 : Int) * 255109737609399253192731029133997178457642042259409095882847759129891673814665 = (51223109432147034163350021889616458828704536798181771733504831045597906823008 : Int) * 255109737609399253192731029133997178457642042259409095882847759129891673814665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH3)) = q11EdgeS004G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 2 3 q11EdgeS004G023082P06LogH3 q11EdgeS004G023082P06LogH2 q11EdgeS004G023082P06LogH3_exact hBridge32
theorem q11EdgeS004G023082P06LogH1_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 1 5 = q11EdgeS004G023082P06LogH1 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH1 = N3.frac (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467) (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH2 = N3.frac (51223109432147034163350021889616458828704536798181771733504831045597906823008) (255109737609399253192731029133997178457642042259409095882847759129891673814665) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (255109737609399253192731029133997178457642042259409095882847759129891673814665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (51223109432147034163350021889616458828704536798181771733504831045597906823008 : Int) * (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) = (1179948628049074828795313739237532320215324162232274199712291799738653589529623720853510043375798112 : Int) * 4191227796376425468168961 * 255109737609399253192731029133997178457642042259409095882847759129891673814665 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH2) = N3.frac (1179948628049074828795313739237532320215324162232274199712291799738653589529623720853510043375798112) (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 + (1179948628049074828795313739237532320215324162232274199712291799738653589529623720853510043375798112 : Int) * 3) * (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) = (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467 : Int) * 3 * 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH2)) = N3.frac (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467) (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467 : Int) * 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 = (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467 : Int) * 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH2)) = q11EdgeS004G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 1 4 q11EdgeS004G023082P06LogH2 q11EdgeS004G023082P06LogH1 q11EdgeS004G023082P06LogH2_exact hBridge32
theorem q11EdgeS004G023082P06LogH0_exact : hsum (q11EdgeS004G023082P06LogY ^ 2) 0 6 = q11EdgeS004G023082P06LogH0 := by
  have hBridge1 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt2 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge6 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge8 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P06LogH0 = N3.frac (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628) (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P06LogH1 = N3.frac (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467) (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065) := rfl
  have hInt19 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23035474439756533893889 : Int) * (357587623092985922581160295711317786318823752882548529667304355508026859894086919308744925039249002467 : Int) * (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) = (8237200551731770496710199632753928481899494416003282609314761382561738992178250602091724293103456406434236905005618477224163 : Int) * 4191227796376425468168961 * 1069223023394810543257094945916240761995825286160948766402776191124864618913671886763674244987619613065 := rfl
  have hBridge23 : ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH1) = N3.frac (8237200551731770496710199632753928481899494416003282609314761382561738992178250602091724293103456406434236905005618477224163) (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 + (8237200551731770496710199632753928481899494416003282609314761382561738992178250602091724293103456406434236905005618477224163 : Int) * 1) * (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) = (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628 : Int) * 1 * 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH1)) = N3.frac (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628) (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628 : Int) * 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 = (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628 : Int) * 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P06LogY ^ 2) * q11EdgeS004G023082P06LogH1)) = q11EdgeS004G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 0 5 q11EdgeS004G023082P06LogH1 q11EdgeS004G023082P06LogH0 q11EdgeS004G023082P06LogH1_exact hBridge32
theorem q11EdgeS004G023082P06LogP0_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P06LogP0 := by
  have hBridge1 : q11EdgeS004G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P06LogP1_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P06LogP1 := by
  have hBridge1 : q11EdgeS004G023082P06LogP1 = N3.frac (23035474439756533893889) (4191227796376425468168961) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23035474439756533893889 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 1 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP0 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23035474439756533893889 : Int) * 4191227796376425468168961 = (23035474439756533893889 : Int) * 4191227796376425468168961 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP0 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 0 q11EdgeS004G023082P06LogP0 q11EdgeS004G023082P06LogP1 q11EdgeS004G023082P06LogP0_exact hBridge19
theorem q11EdgeS004G023082P06LogP2_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P06LogP2 := by
  have hBridge1 : q11EdgeS004G023082P06LogP2 = N3.frac (530633082664676599071406739139144852711544321) (17566390441118387386765821268366133471026043819521) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP1 = N3.frac (23035474439756533893889) (4191227796376425468168961) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17566390441118387386765821268366133471026043819521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23035474439756533893889 : Int) * (23035474439756533893889 : Int) * (17566390441118387386765821268366133471026043819521 : Int) = (530633082664676599071406739139144852711544321 : Int) * 4191227796376425468168961 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP1 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (530633082664676599071406739139144852711544321) (17566390441118387386765821268366133471026043819521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17566390441118387386765821268366133471026043819521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17566390441118387386765821268366133471026043819521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530633082664676599071406739139144852711544321 : Int) * 17566390441118387386765821268366133471026043819521 = (530633082664676599071406739139144852711544321 : Int) * 17566390441118387386765821268366133471026043819521 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP1 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 1 q11EdgeS004G023082P06LogP1 q11EdgeS004G023082P06LogP2 q11EdgeS004G023082P06LogP1_exact hBridge19
theorem q11EdgeS004G023082P06LogP3_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P06LogP3 := by
  have hBridge1 : q11EdgeS004G023082P06LogP3 = N3.frac (12223384812611373718365472486782501140877052361818586924268734554369) (73624743898816523287945462953534539237414730810796275868065731350618087681) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP2 = N3.frac (530633082664676599071406739139144852711544321) (17566390441118387386765821268366133471026043819521) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (17566390441118387386765821268366133471026043819521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73624743898816523287945462953534539237414730810796275868065731350618087681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (530633082664676599071406739139144852711544321 : Int) * (23035474439756533893889 : Int) * (73624743898816523287945462953534539237414730810796275868065731350618087681 : Int) = (12223384812611373718365472486782501140877052361818586924268734554369 : Int) * 17566390441118387386765821268366133471026043819521 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP2 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (12223384812611373718365472486782501140877052361818586924268734554369) (73624743898816523287945462953534539237414730810796275868065731350618087681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73624743898816523287945462953534539237414730810796275868065731350618087681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73624743898816523287945462953534539237414730810796275868065731350618087681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12223384812611373718365472486782501140877052361818586924268734554369 : Int) * 73624743898816523287945462953534539237414730810796275868065731350618087681 = (12223384812611373718365472486782501140877052361818586924268734554369 : Int) * 73624743898816523287945462953534539237414730810796275868065731350618087681 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP2 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 2 q11EdgeS004G023082P06LogP2 q11EdgeS004G023082P06LogP3 q11EdgeS004G023082P06LogP2_exact hBridge19
theorem q11EdgeS004G023082P06LogP4_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P06LogP4 := by
  have hBridge1 : q11EdgeS004G023082P06LogP4 = N3.frac (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041) (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP3 = N3.frac (12223384812611373718365472486782501140877052361818586924268734554369) (73624743898816523287945462953534539237414730810796275868065731350618087681) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (73624743898816523287945462953534539237414730810796275868065731350618087681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12223384812611373718365472486782501140877052361818586924268734554369 : Int) * (23035474439756533893889 : Int) * (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 : Int) = (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041 : Int) * 73624743898816523287945462953534539237414730810796275868065731350618087681 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP3 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041) (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041 : Int) * 308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 = (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041 : Int) * 308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP3 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 3 q11EdgeS004G023082P06LogP3 q11EdgeS004G023082P06LogP4 q11EdgeS004G023082P06LogP3_exact hBridge19
theorem q11EdgeS004G023082P06LogP5_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P06LogP5 := by
  have hBridge1 : q11EdgeS004G023082P06LogP5 = N3.frac (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449) (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP4 = N3.frac (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041) (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281571468418217509038872773483080498115998539395470940020983223269275800980266304747351041 : Int) * (23035474439756533893889 : Int) * (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 : Int) = (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449 : Int) * 308578073129815452599450200841627925539920717506767320751161959920595849614335320855317242420669441 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP4 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449) (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449 : Int) * 1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 = (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449 : Int) * 1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP4 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 4 q11EdgeS004G023082P06LogP4 q11EdgeS004G023082P06LogP5 q11EdgeS004G023082P06LogP4_exact hBridge19
theorem q11EdgeS004G023082P06LogP6_exact : (q11EdgeS004G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P06LogP6 := by
  have hBridge1 : q11EdgeS004G023082P06LogP6 = N3.frac (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161) (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761) := rfl
  have hBridge2 : q11EdgeS004G023082P06LogP5 = N3.frac (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449) (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801) := rfl
  have hBridge3 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hInt4 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge8 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge10 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge9.trans hBridge8
  have hInt11 : (1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6486132363712563550817682910600274286520891965704239454636953361612250332788423100913269528694235608405727688449 : Int) * (23035474439756533893889 : Int) * (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 : Int) = (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161 : Int) * 1293320997453959886929702802397680162493893509988263117534248831948562443374182688273461708840160749460687239798362117420801 * 4191227796376425468168961 := rfl
  have hBridge15 : (q11EdgeS004G023082P06LogP5 * (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161) (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161 : Int) * 5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 = (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161 : Int) * 5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 := rfl
  have hBridge19 : (q11EdgeS004G023082P06LogP5 * (q11EdgeS004G023082P06LogY ^ 2)) = q11EdgeS004G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06LogY ^ 2) 5 q11EdgeS004G023082P06LogP5 q11EdgeS004G023082P06LogP6 q11EdgeS004G023082P06LogP5_exact hBridge19
def q11EdgeS004G023082P06LogPositive : QI := ⟨((299398694311 : Rat) / 549755813888), ((37424836789 : Rat) / 68719476736)⟩
theorem q11EdgeS004G023082P06LogPositive_exact : logPos q11EdgeS004G023082P06LogArgument q11EdgeS004G023082P06LogK = q11EdgeS004G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P06LogArgument q11EdgeS004G023082P06LogK q11EdgeS004G023082P06LogDown q11EdgeS004G023082P06LogUp q11EdgeS004G023082P06LogY q11EdgeS004G023082P06LogH0 q11EdgeS004G023082P06LogP6 q11EdgeS004G023082P06LogPositive
    q11EdgeS004G023082P06LogDown_exact q11EdgeS004G023082P06LogUp_exact q11EdgeS004G023082P06LogY_exact q11EdgeS004G023082P06LogH0_exact q11EdgeS004G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06LogDown = N3.frac (947737208193) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P06LogUp = N3.frac (473868604097) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P06LogY = N3.frac (-151774419583) (2047248835969) := rfl
  have hBridge7 : q11EdgeS004G023082P06LogH0 = N3.frac (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628) (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465) := rfl
  have hBridge8 : q11EdgeS004G023082P06LogP6 = N3.frac (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161) (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (947737208193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947737208192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2047248835969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2047248835968 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151774419583 : Int) * 1 < (0 : Int) * 2047248835969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151774419582 rfl
  have hBridge16 : q11EdgeS004G023082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P06LogY) = N3.frac (151774419583) (2047248835969) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151774419583) (2047248835969))
  have hInt18 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151774419583 : Int) * (4489594456729702778708130409940715691523240506525334984865486964084330605283721265469636545424260453287715522806330355340299628 : Int) * (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) = (-681405592833204847554528783531823977520560301033197641412603373302552044682019868105008346591732344784763507577950188999928120489010815124 : Int) * 2047248835969 * 4481357256177971008211420210307961763041341012109331702256172202701768866291543014867544821131156996881281285901324736863075465 := rfl
  have hBridge22 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0) = N3.frac (-681405592833204847554528783531823977520560301033197641412603373302552044682019868105008346591732344784763507577950188999928120489010815124) (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-681405592833204847554528783531823977520560301033197641412603373302552044682019868105008346591732344784763507577950188999928120489010815124 : Int) * (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) = (-1362811185666409695109057567063647955041120602066395282825206746605104089364039736210016693183464689569527015155900377999856240978021630248 : Int) * 1 * 9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) = N3.frac (-1362811185666409695109057567063647955041120602066395282825206746605104089364039736210016693183464689569527015155900377999856240978021630248) (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11097323006277169621842639601004442839185112342336827754538083552306458590612895435123184432393850984355932193597709233390630391708751798061291419808476893505409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151774419583 : Int) * (149411136277178387791422741543790214455813885695833564256588562904985876473709167975432999603867597192686975590957079202623905016988161 : Int) * (11097323006277169621842639601004442839185112342336827754538083552306458590612895435123184432393850984355932193597709233390630391708751798061291419808476893505409 : Int) = (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 2047248835969 * 5420602914166320870328141951369811519911190951803806361545784046309443302107945698442947239778321871171433979803725084039830842191763031081403957761 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) = N3.frac (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863) (11097323006277169621842639601004442839185112342336827754538083552306458590612895435123184432393850984355932193597709233390630391708751798061291419808476893505409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2047248835969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151774419583 : Int) * (-151774419583 : Int) * (4191227796376425468168961 : Int) = (23035474439756533893889 : Int) * 2047248835969 * 2047248835969 := rfl
  have hBridge37 : (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) = N3.frac (23035474439756533893889) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P06LogY ^ 2) = (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogY) := pow_two q11EdgeS004G023082P06LogY
  have hBridge39 : (q11EdgeS004G023082P06LogY ^ 2) = N3.frac (23035474439756533893889) (4191227796376425468168961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4191227796376425468168961 - (23035474439756533893889 : Int) * 1) * (4191227796376425468168961 : Int) = (4168192321936668934275072 : Int) * 1 * 4191227796376425468168961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2)) = N3.frac (4168192321936668934275072) (4191227796376425468168961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11097323006277169621842639601004442839185112342336827754538083552306458590612895435123184432393850984355932193597709233390630391708751798061291419808476893505409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4191227796376425468168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11036330830981465205251063484487021070048079997749784556525622990907251409805340325588130181666522481968716631687815573843230774092880551240990839207334844039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4168192321936668934275072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 4191227796376425468168961 * (11036330830981465205251063484487021070048079997749784556525622990907251409805340325588130181666522481968716631687815573843230774092880551240990839207334844039168 : Int) = (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 11097323006277169621842639601004442839185112342336827754538083552306458590612895435123184432393850984355932193597709233390630391708751798061291419808476893505409 * (4168192321936668934275072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))) = N3.frac (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863) (11036330830981465205251063484487021070048079997749784556525622990907251409805340325588130181666522481968716631687815573843230774092880551240990839207334844039168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11036330830981465205251063484487021070048079997749784556525622990907251409805340325588130181666522481968716631687815573843230774092880551240990839207334844039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * (5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 : Int) = (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 1 * 11036330830981465205251063484487021070048079997749784556525622990907251409805340325588130181666522481968716631687815573843230774092880551240990839207334844039168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2)))) = N3.frac (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863) (5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G023082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G023082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((473868604097 : Int) * 1099511627776 - (947737208193 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (947737208193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (947737208193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (947737208193 : Int) = (1 : Int) * 1099511627776 * (947737208193 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) / q11EdgeS004G023082P06LogDown) = N3.frac (1) (947737208193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1362811185666409695109057567063647955041120602066395282825206746605104089364039736210016693183464689569527015155900377999856240978021630248 : Int) * 5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 - (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585) * (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) = (-946743186724049034972341342209713896951064362007763319719698357299802371280007153823936336508698759140478260367537275659609746773783209423351626309647374229439741 : Int) * 9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 * 5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) = N3.frac (-946743186724049034972341342209713896951064362007763319719698357299802371280007153823936336508698759140478260367537275659609746773783209423351626309647374229439741) (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-946743186724049034972341342209713896951064362007763319719698357299802371280007153823936336508698759140478260367537275659609746773783209423351626309647374229439741 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) * (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Int) = (331021999056475209909552847772363183010683786920620497315789233158414379993927844289807147521072449547583365596963062637441114771176214949860379631088190536058623863404624711059 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogK : Rat) * L2.lo)) = N3.frac (331021999056475209909552847772363183010683786920620497315789233158414379993927844289807147521072449547583365596963062637441114771176214949860379631088190536058623863404624711059) (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1362811185666409695109057567063647955041120602066395282825206746605104089364039736210016693183464689569527015155900377999856240978021630248 : Int) * 5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 + (22676788487705265215994879863595381176946248701357045296413864018540315778609743728617194717981673485900905932521199119443203634594299890557556863 : Int) * 9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585) * (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) = (-946743186723996651590934743047064948778579456677244573885198222525167655254124325694487748000685653420679722701784844566905622803817295622955713476900186273086211 : Int) * 9174453426271582880461059366205295894399346392265609660806457833026811028372646238976473995777695475743392875846750558537996470258653400585 * 5518165415490732602625531742243510535024039998874892278262811495453625704902670162794065090833261240984358315843907786921615387046440275620495419603667422019584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) = N3.frac (-946743186723996651590934743047064948778579456677244573885198222525167655254124325694487748000685653420679722701784844566905622803817295622955713476900186273086211) (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (947737208193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-946743186723996651590934743047064948778579456677244573885198222525167655254124325694487748000685653420679722701784844566905622803817295622955713476900186273086211 : Int) * 947737208193 + (1 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) * (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) = (-946743186717271706110484764050033059305834286161882737116164600195368762133534982623250176809665901941168743432739078817172727749858395840449157228748845512653571 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 * 947737208193 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) / q11EdgeS004G023082P06LogDown)) = N3.frac (-946743186717271706110484764050033059305834286161882737116164600195368762133534982623250176809665901941168743432739078817172727749858395840449157228748845512653571) (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-946743186717271706110484764050033059305834286161882737116164600195368762133534982623250176809665901941168743432739078817172727749858395840449157228748845512653571 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520) * (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Int) = (331021999057121546357099812342844734543549555830854170151281035689001968278216796018431023843646630268612328887626840329832887315915416216797343175260207369853011891515342090861 : Int) * 6373481054891796156032489162291254667952766198700500581393547277248937689162584038027145179912416733336933854799713493894465772038638518341672209642235872432619520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) / q11EdgeS004G023082P06LogDown)) + ((q11EdgeS004G023082P06LogK : Rat) * L2.hi)) = N3.frac (331021999057121546357099812342844734543549555830854170151281035689001968278216796018431023843646630268612328887626840329832887315915416216797343175260207369853011891515342090861) (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (598797388622 : Int) * 607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 ≤ (331021999056475209909552847772363183010683786920620497315789233158414379993927844289807147521072449547583365596963062637441114771176214949860379631088190536058623863404624711059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55257190890303913804459417289087873829281197824191427147272476152848591122466288843254339404557497458257132574178298188241442924379892621982442671480322070536793382874758774784 rfl
  have hInt115 : (331021999056475209909552847772363183010683786920620497315789233158414379993927844289807147521072449547583365596963062637441114771176214949860379631088190536058623863404624711059 : Int) * 1099511627776 < ((598797388622 : Int)+1) * 607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552565327924907969362091139112284527212967165546751697756744712610668568259646599304781204028862372282890276368970647991574399898518830822162017018826901481463206617125241225215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogK : Rat) * L2.lo))) = N3.frac (598797388622) 1099511627776 := root129_rdn_cert (598797388622 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((598797388624 : Int)-1) * 607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 < (331021999057121546357099812342844734543549555830854170151281035689001968278216796018431023843646630268612328887626840329832887315915416216797343175260207369853011891515342090861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158089111608412287735880266966985009387912078331873568153970511589983793612280668587661095059290409076589357714104193384570570509423445213182290055314325800318505600065403355135 rfl
  have hInt119 : (331021999057121546357099812342844734543549555830854170151281035689001968278216796018431023843646630268612328887626840329832887315915416216797343175260207369853011891515342090861 : Int) * 1099511627776 ≤ (598797388624 : Int) * 607822518815211883166550556401372401042248363370943124904017188763517159382112888148035543433419869741147408943148946179815842822898723444144459690307223552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449733407206799595430670289434387391654336285039069556750046677173533365769832219560374448374129460664558051229044752795245272313475278230962169634992897751681494399934596644864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) / q11EdgeS004G023082P06LogDown)) + ((q11EdgeS004G023082P06LogK : Rat) * L2.hi))) = N3.frac (598797388624) 1099511627776 := root129_rup_cert (598797388624 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P06LogPositive.lo = N3.frac (299398694311) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082P06LogPositive.hi = N3.frac (37424836789) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (598797388622 : Int) * 549755813888 = (299398694311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogK : Rat) * L2.lo))) = q11EdgeS004G023082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (598797388624 : Int) * 68719476736 = (37424836789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P06LogY * q11EdgeS004G023082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P06LogY) * q11EdgeS004G023082P06LogP6) / ((1 : Rat) - (q11EdgeS004G023082P06LogY ^ 2))))) + ((q11EdgeS004G023082P06LogUp - q11EdgeS004G023082P06LogDown) / q11EdgeS004G023082P06LogDown)) + ((q11EdgeS004G023082P06LogK : Rat) * L2.hi))) = q11EdgeS004G023082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P06LogValue : QI := ⟨((299398694311 : Rat) / 549755813888), ((37424836789 : Rat) / 68719476736)⟩
theorem q11EdgeS004G023082P06LogValue_exact : logI q11EdgeS004G023082P06LogArgument = q11EdgeS004G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P06LogArgument q11EdgeS004G023082P06LogK q11EdgeS004G023082P06LogPositive q11EdgeS004G023082P06LogValue q11EdgeS004G023082P06LogK_exact q11EdgeS004G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06LogArgument = N3.frac (229910464787747971646174947907730513198001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (229910464787747971646174947907730513198001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229910464787747971646174947907730513198000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P06LogPositive.lo = N3.frac (299398694311) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P06LogPositive.hi = N3.frac (37424836789) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G023082P06LogValue.lo = N3.frac (299398694311) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P06LogValue.hi = N3.frac (37424836789) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (299398694311 : Int) * 549755813888 = (299398694311 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P06LogPositive.lo = q11EdgeS004G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37424836789 : Int) * 68719476736 = (37424836789 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G023082P06LogPositive.hi = q11EdgeS004G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P06AtanMagnitude : Rat := ((378894566616356099001 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P06AtanReduced : Rat := ((293852636837500000000 : Rat) / 378894566616356099001)
def q11EdgeS004G023082P06AtanRatio : Rat := ((38726847500931702997 : Rat) / 2397136176977924396004)
def q11EdgeS004G023082P06AtanDown : Rat := ((17763120653 : Rat) / 1099511627776)
def q11EdgeS004G023082P06AtanUp : Rat := ((8881560327 : Rat) / 549755813888)
def q11EdgeS004G023082P06AtanIndex : Nat := 3
theorem q11EdgeS004G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P06AtanArgument = q11EdgeS004G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P06AtanArgument = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (378894566616356099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378894566616356099001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P06AtanMagnitude = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (378894566616356099001 : Int) * 293852636837500000000 = (378894566616356099001 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P06AtanArgument = q11EdgeS004G023082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P06AtanMagnitude = q11EdgeS004G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P06AtanMagnitude = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (378894566616356099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85041929778856099000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (378894566616356099001 : Int) = (293852636837500000000 : Int) * 1 * (378894566616356099001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P06AtanMagnitude) = N3.frac (293852636837500000000) (378894566616356099001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P06AtanReduced = N3.frac (293852636837500000000) (378894566616356099001) := rfl
  have hInt14 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 378894566616356099001 = (293852636837500000000 : Int) * 378894566616356099001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P06AtanMagnitude) = q11EdgeS004G023082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P06AtanIndex_exact : atIdx q11EdgeS004G023082P06AtanReduced = q11EdgeS004G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P06AtanReduced = N3.frac (293852636837500000000) (378894566616356099001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (378894566616356099001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378894566616356099000 rfl
  have hInt12 : (1 : Int) * 378894566616356099001 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1971926528083643900999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (378894566616356099001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378894566616356099000 rfl
  have hInt24 : (3 : Int) * 378894566616356099001 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1214137394850931702997 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (378894566616356099001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378894566616356099000 rfl
  have hInt36 : (5 : Int) * 378894566616356099001 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456348261618219504995 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G023082P06AtanIndex]
theorem q11EdgeS004G023082P06AtanRatio_exact : (q11EdgeS004G023082P06AtanReduced - (q11EdgeS004G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P06AtanReduced * ((q11EdgeS004G023082P06AtanIndex : Rat) / 4)) = q11EdgeS004G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P06AtanReduced = N3.frac (293852636837500000000) (378894566616356099001) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G023082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G023082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1515578266465424396004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 4 - (3 : Int) * 378894566616356099001) * (1515578266465424396004 : Int) = (38726847500931702997 : Int) * 378894566616356099001 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082P06AtanReduced - ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (38726847500931702997) (1515578266465424396004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (378894566616356099001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126298188872118699667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (3 : Int) * (126298188872118699667 : Int) = (73463159209375000000 : Int) * 378894566616356099001 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082P06AtanReduced * ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (73463159209375000000) (126298188872118699667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126298188872118699667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126298188872118699667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 126298188872118699667 + (73463159209375000000 : Int) * 1) * (126298188872118699667 : Int) = (199761348081493699667 : Int) * 1 * 126298188872118699667 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P06AtanReduced * ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (199761348081493699667) (126298188872118699667) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1515578266465424396004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126298188872118699667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2397136176977924396004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199761348081493699667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38726847500931702997 : Int) * 126298188872118699667 * (2397136176977924396004 : Int) = (38726847500931702997 : Int) * 1515578266465424396004 * (199761348081493699667 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P06AtanReduced - ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P06AtanReduced * ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38726847500931702997) (2397136176977924396004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P06AtanRatio = N3.frac (38726847500931702997) (2397136176977924396004) := rfl
  have hInt35 : (2397136176977924396004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2397136176977924396004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38726847500931702997 : Int) * 2397136176977924396004 = (38726847500931702997 : Int) * 2397136176977924396004 := rfl
  have hBridge38 : ((q11EdgeS004G023082P06AtanReduced - ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P06AtanReduced * ((q11EdgeS004G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P06AtanDown_exact : rdn q11EdgeS004G023082P06AtanRatio = q11EdgeS004G023082P06AtanDown := by
  have hBridge1 : q11EdgeS004G023082P06AtanRatio = N3.frac (38726847500931702997) (2397136176977924396004) := rfl
  have hInt2 : 0 < (2397136176977924396004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17763120653 : Int) * 2397136176977924396004 ≤ (38726847500931702997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1052302475104044574060 rfl
  have hInt4 : (38726847500931702997 : Int) * 1099511627776 < ((17763120653 : Int)+1) * 2397136176977924396004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344833701873879821943 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P06AtanRatio) = N3.frac (17763120653) 1099511627776 := root129_rdn_cert (17763120653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17763120653 : Int) * 1099511627776 = (17763120653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P06AtanRatio) = q11EdgeS004G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P06AtanUp_exact : rup q11EdgeS004G023082P06AtanRatio = q11EdgeS004G023082P06AtanUp := by
  have hBridge1 : q11EdgeS004G023082P06AtanRatio = N3.frac (38726847500931702997) (2397136176977924396004) := rfl
  have hInt2 : 0 < (2397136176977924396004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17763120654 : Int)-1) * 2397136176977924396004 < (38726847500931702997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052302475104044574059 rfl
  have hInt4 : (38726847500931702997 : Int) * 1099511627776 ≤ (17763120654 : Int) * 2397136176977924396004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344833701873879821944 rfl
  have hBridge5 : (rup q11EdgeS004G023082P06AtanRatio) = N3.frac (17763120654) 1099511627776 := root129_rup_cert (17763120654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P06AtanUp = N3.frac (8881560327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17763120654 : Int) * 549755813888 = (8881560327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P06AtanRatio) = q11EdgeS004G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P06AtanH0 : Rat := ((8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G023082P06AtanH1 : Rat := ((2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G023082P06AtanH2 : Rat := ((1224196795269265798895468677120740414458443354937232939764424342464010411613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G023082P06AtanH3 : Rat := ((144659296679697782255968198902803966016167282064559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G023082P06AtanH4 : Rat := ((13295344259662923605450255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P06AtanP1 : Rat := ((315528455333035146409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P06AtanP2 : Rat := ((99558206124851155525173544933664065595281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P06AtanP3 : Rat := ((31413446994302203960829927353451100928414021499201587574495929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P06AtanP4 : Rat := ((9911836406798350137814342980483039351296963093096460139082972275637181908889468961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P06AtanP5 : Rat := ((3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P06AtanP6 : Rat := ((986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P06AtanH6_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 6 0 = q11EdgeS004G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P06AtanH5_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 5 1 = q11EdgeS004G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-315528455333035146409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH6)) = q11EdgeS004G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 5 0 q11EdgeS004G023082P06AtanH6 q11EdgeS004G023082P06AtanH5 q11EdgeS004G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b2c2863521794d8 : q11EdgeS004G023082P06AtanH4 = N3.frac (13295344259662923605450255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanH4_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 4 2 = q11EdgeS004G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH4 = N3.frac (13295344259662923605450255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b2c2863521794d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-315528455333035146409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-315528455333035146409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH5) = N3.frac (-315528455333035146409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-315528455333035146409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295344259662923605450255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH5)) = N3.frac (13295344259662923605450255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295344259662923605450255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295344259662923605450255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH5)) = q11EdgeS004G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 4 1 q11EdgeS004G023082P06AtanH5 q11EdgeS004G023082P06AtanH4 q11EdgeS004G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_79722786280fd74f : q11EdgeS004G023082P06AtanH3 = N3.frac (144659296679697782255968198902803966016167282064559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanH3_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 3 3 = q11EdgeS004G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH3 = N3.frac (144659296679697782255968198902803966016167282064559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79722786280fd74f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH4 = N3.frac (13295344259662923605450255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b2c2863521794d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-315528455333035146409 : Int) * (13295344259662923605450255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4195059437372378028085648015436132824291384295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH4) = N3.frac (-4195059437372378028085648015436132824291384295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4195059437372378028085648015436132824291384295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144659296679697782255968198902803966016167282064559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH4)) = N3.frac (144659296679697782255968198902803966016167282064559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144659296679697782255968198902803966016167282064559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144659296679697782255968198902803966016167282064559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH4)) = q11EdgeS004G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 3 2 q11EdgeS004G023082P06AtanH4 q11EdgeS004G023082P06AtanH3 q11EdgeS004G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2abc490bd32eb115 : q11EdgeS004G023082P06AtanH2 = N3.frac (1224196795269265798895468677120740414458443354937232939764424342464010411613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanH2_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 2 4 = q11EdgeS004G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH2 = N3.frac (1224196795269265798895468677120740414458443354937232939764424342464010411613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2abc490bd32eb115
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH3 = N3.frac (144659296679697782255968198902803966016167282064559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79722786280fd74f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-315528455333035146409 : Int) * (144659296679697782255968198902803966016167282064559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-45644124430908301151298178820423402000597119514199642769751006355018631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH3) = N3.frac (-45644124430908301151298178820423402000597119514199642769751006355018631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-45644124430908301151298178820423402000597119514199642769751006355018631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224196795269265798895468677120740414458443354937232939764424342464010411613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH3)) = N3.frac (1224196795269265798895468677120740414458443354937232939764424342464010411613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224196795269265798895468677120740414458443354937232939764424342464010411613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224196795269265798895468677120740414458443354937232939764424342464010411613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH3)) = q11EdgeS004G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 2 3 q11EdgeS004G023082P06AtanH3 q11EdgeS004G023082P06AtanH2 q11EdgeS004G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a6f724d798ed3cf : q11EdgeS004G023082P06AtanH1 = N3.frac (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanH1_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 1 5 = q11EdgeS004G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH1 = N3.frac (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6f724d798ed3cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH2 = N3.frac (1224196795269265798895468677120740414458443354937232939764424342464010411613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2abc490bd32eb115
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-315528455333035146409 : Int) * (1224196795269265798895468677120740414458443354937232939764424342464010411613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-386268923834963305455756472105889832801711625988012754616731401841842637142269211159835808847717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH2) = N3.frac (-386268923834963305455756472105889832801711625988012754616731401841842637142269211159835808847717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-386268923834963305455756472105889832801711625988012754616731401841842637142269211159835808847717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH2)) = N3.frac (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH2)) = q11EdgeS004G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 1 4 q11EdgeS004G023082P06AtanH2 q11EdgeS004G023082P06AtanH1 q11EdgeS004G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d89633ac48d4a6b : q11EdgeS004G023082P06AtanH0 = N3.frac (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanH0_exact : hsum (-q11EdgeS004G023082P06AtanDown ^ 2) 0 6 = q11EdgeS004G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge8 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (-315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P06AtanH0 = N3.frac (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d89633ac48d4a6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P06AtanH1 = N3.frac (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a6f724d798ed3cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-315528455333035146409 : Int) * (2466678757564816181860794314153726802533322011695945936534216325632821940639497566065361374602897563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-778307338177236733391104228450892054966650326982586079384471097228122560265287253573566482547905282031024649129334301267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH1) = N3.frac (-778307338177236733391104228450892054966650326982586079384471097228122560265287253573566482547905282031024649129334301267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-778307338177236733391104228450892054966650326982586079384471097228122560265287253573566482547905282031024649129334301267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH1)) = N3.frac (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P06AtanDown ^ 2)) * q11EdgeS004G023082P06AtanH1)) = q11EdgeS004G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P06AtanDown ^ 2) 0 5 q11EdgeS004G023082P06AtanH1 q11EdgeS004G023082P06AtanH0 q11EdgeS004G023082P06AtanH1_exact hBridge33
theorem q11EdgeS004G023082P06AtanP0_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bef142b5946460b : q11EdgeS004G023082P06AtanP1 = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP1_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP1 = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bef142b5946460b
  have hBridge2 : q11EdgeS004G023082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP0 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315528455333035146409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (315528455333035146409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP0 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 0 q11EdgeS004G023082P06AtanP0 q11EdgeS004G023082P06AtanP1 q11EdgeS004G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1bdff78b58e4705a : q11EdgeS004G023082P06AtanP2 = N3.frac (99558206124851155525173544933664065595281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP2_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP2 = N3.frac (99558206124851155525173544933664065595281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bdff78b58e4705a
  have hBridge2 : q11EdgeS004G023082P06AtanP1 = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bef142b5946460b
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315528455333035146409 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (99558206124851155525173544933664065595281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP1 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (99558206124851155525173544933664065595281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99558206124851155525173544933664065595281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (99558206124851155525173544933664065595281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP1 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 1 q11EdgeS004G023082P06AtanP1 q11EdgeS004G023082P06AtanP2 q11EdgeS004G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a035c1720fa5e79 : q11EdgeS004G023082P06AtanP3 = N3.frac (31413446994302203960829927353451100928414021499201587574495929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP3_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP3 = N3.frac (31413446994302203960829927353451100928414021499201587574495929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a035c1720fa5e79
  have hBridge2 : q11EdgeS004G023082P06AtanP2 = N3.frac (99558206124851155525173544933664065595281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bdff78b58e4705a
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99558206124851155525173544933664065595281 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31413446994302203960829927353451100928414021499201587574495929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP2 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (31413446994302203960829927353451100928414021499201587574495929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31413446994302203960829927353451100928414021499201587574495929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31413446994302203960829927353451100928414021499201587574495929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP2 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 2 q11EdgeS004G023082P06AtanP2 q11EdgeS004G023082P06AtanP3 q11EdgeS004G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82d673e3cf3a82ca : q11EdgeS004G023082P06AtanP4 = N3.frac (9911836406798350137814342980483039351296963093096460139082972275637181908889468961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP4_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP4 = N3.frac (9911836406798350137814342980483039351296963093096460139082972275637181908889468961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82d673e3cf3a82ca
  have hBridge2 : q11EdgeS004G023082P06AtanP3 = N3.frac (31413446994302203960829927353451100928414021499201587574495929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a035c1720fa5e79
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31413446994302203960829927353451100928414021499201587574495929 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9911836406798350137814342980483039351296963093096460139082972275637181908889468961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP3 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (9911836406798350137814342980483039351296963093096460139082972275637181908889468961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9911836406798350137814342980483039351296963093096460139082972275637181908889468961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9911836406798350137814342980483039351296963093096460139082972275637181908889468961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP3 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 3 q11EdgeS004G023082P06AtanP3 q11EdgeS004G023082P06AtanP4 q11EdgeS004G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17902a5a1f946252 : q11EdgeS004G023082P06AtanP5 = N3.frac (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP5_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP5 = N3.frac (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17902a5a1f946252
  have hBridge2 : q11EdgeS004G023082P06AtanP4 = N3.frac (9911836406798350137814342980483039351296963093096460139082972275637181908889468961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82d673e3cf3a82ca
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9911836406798350137814342980483039351296963093096460139082972275637181908889468961 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP4 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP4 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 4 q11EdgeS004G023082P06AtanP4 q11EdgeS004G023082P06AtanP5 q11EdgeS004G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d27faa941049135 : q11EdgeS004G023082P06AtanP6 = N3.frac (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanP6_exact : (q11EdgeS004G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P06AtanP6 = N3.frac (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d27faa941049135
  have hBridge2 : q11EdgeS004G023082P06AtanP5 = N3.frac (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_17902a5a1f946252
  have hBridge3 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17763120653 : Int) * (17763120653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (315528455333035146409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P06AtanDown ^ 2) = (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanDown) := pow_two q11EdgeS004G023082P06AtanDown
  have hBridge10 : (q11EdgeS004G023082P06AtanDown ^ 2) = N3.frac (315528455333035146409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3127466430950824804453741738558553601984243450857239721400384458518764323081561687825955649024896111049 : Int) * (315528455333035146409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P06AtanP5 * (q11EdgeS004G023082P06AtanDown ^ 2)) = N3.frac (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P06AtanP5 * (q11EdgeS004G023082P06AtanDown ^ 2)) = q11EdgeS004G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P06AtanDown ^ 2) 5 q11EdgeS004G023082P06AtanP5 q11EdgeS004G023082P06AtanP6 q11EdgeS004G023082P06AtanP5_exact hBridge19
def q11EdgeS004G023082P06AtanSeries : QI := ⟨((2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227 : Rat) / (45045 * 2 ^ 520)), ((2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G023082P06AtanShifted : QI := ⟨((9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082P06AtanPositive : QI := ⟨((13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G023082P06AtanValue : QI := ⟨((1001810299063 : Rat) / 1099511627776), ((1001810299065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c1f91e4bd1e5a694 : q11EdgeS004G023082P06AtanSeries.lo = N3.frac (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12cb00a564c38d66 : q11EdgeS004G023082P06AtanSeries.hi = N3.frac (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanSeries_exact : atser q11EdgeS004G023082P06AtanRatio = q11EdgeS004G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P06AtanRatio q11EdgeS004G023082P06AtanDown q11EdgeS004G023082P06AtanUp q11EdgeS004G023082P06AtanH0 q11EdgeS004G023082P06AtanP6 q11EdgeS004G023082P06AtanSeries
    q11EdgeS004G023082P06AtanDown_exact q11EdgeS004G023082P06AtanUp_exact q11EdgeS004G023082P06AtanH0_exact q11EdgeS004G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06AtanDown = N3.frac (17763120653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P06AtanUp = N3.frac (8881560327) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P06AtanH0 = N3.frac (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d89633ac48d4a6b
  have hBridge7 : q11EdgeS004G023082P06AtanP6 = N3.frac (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d27faa941049135
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17763120653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17763120653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17763120653 : Int) * (8946717520232961026424368826761985252497463921826276885878850199316115887728089452138147582633129680643373466236440730246573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (158921622760207055379822784649145199353919121219914716429651128031365264601044254995506584334232569952263601545696718516653302638772169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) = N3.frac (158921622760207055379822784649145199353919121219914716429651128031365264601044254995506584334232569952263601545696718516653302638772169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17763120653 : Int) * (986804652063834172245906877566955020237495369848950105425433971776624704022730861958149769588830018938146293724218437573041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) = N3.frac (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat)) = N3.frac (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((158921622760207055379822784649145199353919121219914716429651128031365264601044254995506584334232569952263601545696718516653302638772169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) - ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat))) = N3.frac (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((158921622760207055379822784649145199353919121219914716429651128031365264601044254995506584334232569952263601545696718516653302638772169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17528730095551571859388427851624321110302686969155759108049053535553181382656182755509302193850537827506567559588068814737075783115773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2497617889648312871371198624226552682479021529095271932663959064855583114606558852519652668036629710367471997166959829942003757407772201999888783229236251958117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) + ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat))) = N3.frac (2497617889648312871371198624226552682479021529095271932663959064855583114606558852519652668036629710367471997166959829942003757407772201999888783229236251958117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8881560327 : Int) * 1099511627776 - (17763120653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G023082P06AtanUp - q11EdgeS004G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2497617889648312871371198624226552682479021529095271932663959064855583114606558852519652668036629710367471997166959829942003757407772201999888783229236251958117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) + ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P06AtanUp - q11EdgeS004G023082P06AtanDown)) = N3.frac (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P06AtanSeries.lo = N3.frac (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1f91e4bd1e5a694
  have hBridge52 : q11EdgeS004G023082P06AtanSeries.hi = N3.frac (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12cb00a564c38d66
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) - ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat))) = q11EdgeS004G023082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanH0) + ((q11EdgeS004G023082P06AtanDown * q11EdgeS004G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P06AtanUp - q11EdgeS004G023082P06AtanDown)) = q11EdgeS004G023082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_55442613ea36c440 : q11EdgeS004G023082P06AtanShifted.lo = N3.frac (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45bd65882ffa1f09 : q11EdgeS004G023082P06AtanShifted.hi = N3.frac (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanShifted_exact : atanS q11EdgeS004G023082P06AtanReduced = q11EdgeS004G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P06AtanReduced q11EdgeS004G023082P06AtanRatio q11EdgeS004G023082P06AtanIndex q11EdgeS004G023082P06AtanSeries q11EdgeS004G023082P06AtanShifted
    q11EdgeS004G023082P06AtanIndex_exact q11EdgeS004G023082P06AtanRatio_exact q11EdgeS004G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P06AtanSeries.lo = N3.frac (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1f91e4bd1e5a694
  have hBridge9 : q11EdgeS004G023082P06AtanSeries.hi = N3.frac (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12cb00a564c38d66
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2497617889648312871371077150126990510086035967290260176118664667234886865195940072578651284489647903020976317702756445714859136894584256683002655294059259651227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G023082P06AtanSeries.lo) = N3.frac (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2497617889788932034820182494289136729695054705337717536000302690346033839852883722494789010394948898779966993007854234054367518736097656064362324040858092936037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G023082P06AtanSeries.hi) = N3.frac (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P06AtanShifted.lo = N3.frac (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55442613ea36c440
  have hBridge21 : q11EdgeS004G023082P06AtanShifted.hi = N3.frac (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45bd65882ffa1f09
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G023082P06AtanSeries.lo) = q11EdgeS004G023082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G023082P06AtanSeries.hi) = q11EdgeS004G023082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d31afdc10a4e91c : q11EdgeS004G023082P06AtanPositive.lo = N3.frac (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_248f975062807430 : q11EdgeS004G023082P06AtanPositive.hi = N3.frac (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P06AtanPositive_exact : atanP q11EdgeS004G023082P06AtanMagnitude = q11EdgeS004G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P06AtanMagnitude q11EdgeS004G023082P06AtanReduced q11EdgeS004G023082P06AtanShifted q11EdgeS004G023082P06AtanPositive
    q11EdgeS004G023082P06AtanReduced_exact q11EdgeS004G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06AtanMagnitude = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (378894566616356099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85041929778856099000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P06AtanShifted.lo = N3.frac (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55442613ea36c440
  have hBridge24 : q11EdgeS004G023082P06AtanShifted.hi = N3.frac (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45bd65882ffa1f09
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9726607526180581413742088510633671758505654472310172234349394141499370649916124541553100972948371062398806269582117462849847651137131088057035842141819591535701886052136201301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P06AtanShifted.hi) = N3.frac (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9726607526167170925269749095134705743937831195905336720412627623892766591579863702741641992173169769960974293186329708928912541234288754548878040635631918787605544103418450859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P06AtanShifted.lo) = N3.frac (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P06AtanPositive.lo = N3.frac (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d31afdc10a4e91c
  have hBridge46 : q11EdgeS004G023082P06AtanPositive.hi = N3.frac (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_248f975062807430
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P06AtanShifted.hi) = q11EdgeS004G023082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P06AtanShifted.lo) = q11EdgeS004G023082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P06AtanValue_exact : atanI q11EdgeS004G023082P06AtanArgument = q11EdgeS004G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P06AtanArgument q11EdgeS004G023082P06AtanMagnitude q11EdgeS004G023082P06AtanPositive q11EdgeS004G023082P06AtanValue
    q11EdgeS004G023082P06AtanMagnitude_exact q11EdgeS004G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06AtanArgument = N3.frac (378894566616356099001) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (378894566616356099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378894566616356099001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P06AtanPositive.lo = N3.frac (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d31afdc10a4e91c
  have hBridge10 : q11EdgeS004G023082P06AtanPositive.hi = N3.frac (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_248f975062807430
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1001810299063 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8728085802532903845535855179454376632841518298041227608196008709020358104440739674708084429544794770012610370449894023978018111711980008275879591582317752143018649228970819584 rfl
  have hInt13 : (13434765452279915516230880117231726698423778341621754323538388185173246504268577111055504974751516289087870556415735631560381564322601007350067929836795352607783033680009810859 : Int) * 1099511627776 < ((1001810299063 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6016902190735267207938557809905543748318345798359757736031477258568676581464116857763605701337240505873558698202700315883001020398960744732838760944026439856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P06AtanPositive.lo) = N3.frac (1001810299063) 1099511627776 := root129_rdn_cert (1001810299063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1001810299065 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8728085899819355828173280537945438876149944420902132649224648425470554572766393784370726128450870227662149709338863745255409792567858702196970130257133127977612876039151681535 rfl
  have hInt17 : (13434765452293326004776944472697033568258973682973389439380954023261855489325975379704909128956241864188060983465933561860747519568706312557530827003537729120922967391359282261 : Int) * 1099511627776 ≤ (1001810299065 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6016902093448815225301132451414481505009919675498852695002837542118480113138462748100964002431165048224019359313730594605609339543082050811748222269211064022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G023082P06AtanPositive.hi) = N3.frac (1001810299065) 1099511627776 := root129_rup_cert (1001810299065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P06AtanValue.lo = N3.frac (1001810299063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082P06AtanValue.hi = N3.frac (1001810299065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1001810299063 : Int) * 1099511627776 = (1001810299063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P06AtanPositive.lo) = q11EdgeS004G023082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1001810299065 : Int) * 1099511627776 = (1001810299065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P06AtanPositive.hi) = q11EdgeS004G023082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P06 : EV := ⟨⟨((-24025345799 : Rat) / 1099511627776), ((-24025345795 : Rat) / 1099511627776)⟩, ⟨((299398694311 : Rat) / 1099511627776), ((37424836789 : Rat) / 137438953472)⟩, ⟨((1001810299063 : Rat) / 1099511627776), ((1001810299065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082P06AtU_exact : edge q11EdgeS004G023082P06U q11EdgeS004G023082Y = q11EdgeS004G023082P06 := by
  refine q11Edge082_exact q11EdgeS004G023082P06U q11EdgeS004G023082Y q11EdgeS004G023082P06LogArgument q11EdgeS004G023082P06AtanArgument q11EdgeS004G023082P06LogValue q11EdgeS004G023082P06AtanValue q11EdgeS004G023082P06
    q11EdgeS004G023082P06LogArgument_exact q11EdgeS004G023082P06AtanArgument_exact q11EdgeS004G023082P06LogValue_exact q11EdgeS004G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P06U = N3.frac (378894566616356099001) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (378894566616356099001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 378894566616356099001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P06LogValue.lo = N3.frac (299398694311) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P06LogValue.hi = N3.frac (37424836789) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (299398694311 : Int) * (1099511627776 : Int) = (299398694311 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) = N3.frac (299398694311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (37424836789 : Int) * (137438953472 : Int) = (37424836789 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) = N3.frac (37424836789) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P06AtanValue.lo = N3.frac (1001810299063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082P06AtanValue.hi = N3.frac (1001810299065) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((299398694311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-800112933465 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-800112933465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (80306397047549336999086260224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (378894566616356099001 : Int) * (-800112933465 : Int) * (80306397047549336999086260224000 : Int) = (-60631688633872507524146813193693 : Int) * 365191213166096245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (-60631688633872507524146813193693) (80306397047549336999086260224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1001810299063 : Int) * (2509574907735916781221445632 : Int) = (1839903737441418784582890625 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.lo) = N3.frac (1839903737441418784582890625) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (80306397047549336999086260224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (80306397047549336999086260224000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-60631688633872507524146813193693 : Int) * 2509574907735916781221445632 + (1839903737441418784582890625 : Int) * 80306397047549336999086260224000) * (80306397047549336999086260224000 : Int) = (-1754769035747106417494313193693 : Int) * 80306397047549336999086260224000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.lo)) = N3.frac (-1754769035747106417494313193693) (80306397047549336999086260224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((37424836789 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-100014116683 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-100014116683) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (378894566616356099001 : Int) * (-100014116683 : Int) * (50191498154718335624428912640000 : Int) = (-37894805396122955381764713733683 : Int) * 365191213166096245000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (-37894805396122955381764713733683) (50191498154718335624428912640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1001810299065 : Int) * (2509574907735916781221445632 : Int) = (1839903737445091942543359375 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.hi) = N3.frac (1839903737445091942543359375) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (50191498154718335624428912640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37894805396122955381764713733683 : Int) * 2509574907735916781221445632 + (1839903737445091942543359375 : Int) * 50191498154718335624428912640000) * (50191498154718335624428912640000 : Int) = (-1096730647221116530897526233683 : Int) * 50191498154718335624428912640000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.hi)) = N3.frac (-1096730647221116530897526233683) (50191498154718335624428912640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (80306397047549336999086260224000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-24025345799 : Int) * 80306397047549336999086260224000 ≤ (-1754769035747106417494313193693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73942557535164206090755592159232 rfl
  have hInt80 : (-1754769035747106417494313193693 : Int) * 1099511627776 < ((-24025345799 : Int)+1) * 80306397047549336999086260224000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6363839512385130908330668064767 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.lo))) = N3.frac (-24025345799) 1099511627776 := root129_rdn_cert (-24025345799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (50191498154718335624428912640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-24025345795 : Int)-1) * 50191498154718335624428912640000 < (-1096730647221116530897526233683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28488074471168943747817371860991 rfl
  have hInt84 : (-1096730647221116530897526233683 : Int) * 1099511627776 ≤ (-24025345795 : Int) * 50191498154718335624428912640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21703423683549391876611540779008 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.hi))) = N3.frac (-24025345795) 1099511627776 := root129_rup_cert (-24025345795 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P06.g.lo = N3.frac (-24025345799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-24025345799 : Int) * 1099511627776 = (-24025345799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.lo))) = q11EdgeS004G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P06.g.hi = N3.frac (-24025345795) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-24025345795 : Int) * 1099511627776 = (-24025345795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P06AtanValue.hi))) = q11EdgeS004G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P06.l.lo = N3.frac (299398694311) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (299398694311 : Int) * 1099511627776 = (299398694311 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.lo) = q11EdgeS004G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P06.l.hi = N3.frac (37424836789) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (37424836789 : Int) * 137438953472 = (37424836789 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P06LogValue.hi) = q11EdgeS004G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P06.a.lo = N3.frac (1001810299063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1001810299063 : Int) * 1099511627776 = (1001810299063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082P06AtanValue.lo = q11EdgeS004G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P06.a.hi = N3.frac (1001810299065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1001810299065 : Int) * 1099511627776 = (1001810299065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082P06AtanValue.hi = q11EdgeS004G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P06_exact : edge (q11EdgeS004G023082X - pinnedEdge 6) q11EdgeS004G023082Y = q11EdgeS004G023082P06 := by
  rw [q11EdgeS004G023082P06U_exact]
  exact q11EdgeS004G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
