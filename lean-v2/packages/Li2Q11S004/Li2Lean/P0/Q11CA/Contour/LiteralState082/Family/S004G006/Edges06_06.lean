/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P06U : Rat := ((1634297838413157499161 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082P06LogArgument : Rat := ((3375922584068063163340942346948971715703921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082P06AtanArgument : Rat := ((544765946137719166387 : Rat) / 279879569225000000000)
theorem q11EdgeS004G006082P06U_exact : q11EdgeS004G006082X - pinnedEdge 6 = q11EdgeS004G006082P06U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (32 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (1634297838413157499161 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 6) = N3.frac (1634297838413157499161) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P06U = N3.frac (1634297838413157499161) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1634297838413157499161 : Int) * 1357548392963695445000 = (1634297838413157499161 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 6) = q11EdgeS004G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P06LogArgument_exact : q11EdgeS004G006082P06U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P06LogArgument := by
  have hBridge1 : q11EdgeS004G006082P06U = N3.frac (1634297838413157499161) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1634297838413157499161 : Int) * (1634297838413157499161 : Int) * (1842937639238312068403657790713748025000000 : Int) = (2670929424641919059435317346948971715703921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082P06U * q11EdgeS004G006082P06U) = N3.frac (2670929424641919059435317346948971715703921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06U ^ 2) = (q11EdgeS004G006082P06U * q11EdgeS004G006082P06U) := pow_two q11EdgeS004G006082P06U
  have hBridge8 : (q11EdgeS004G006082P06U ^ 2) = N3.frac (2670929424641919059435317346948971715703921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2670929424641919059435317346948971715703921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P06U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P06LogArgument = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 = (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P06U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P06AtanArgument_exact : q11EdgeS004G006082P06U / q11EdgeS004G006082Y = q11EdgeS004G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P06U = N3.frac (1634297838413157499161) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1634297838413157499161 : Int) * 271509678592739089 * (279879569225000000000 : Int) = (544765946137719166387 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P06U / q11EdgeS004G006082Y) = N3.frac (544765946137719166387) (279879569225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P06AtanArgument = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hInt10 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (544765946137719166387 : Int) * 279879569225000000000 = (544765946137719166387 : Int) * 279879569225000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P06U / q11EdgeS004G006082Y) = q11EdgeS004G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P06LogK : Int := 1
def q11EdgeS004G006082P06LogDown : Rat := ((1007051474945 : Rat) / 1099511627776)
def q11EdgeS004G006082P06LogUp : Rat := ((503525737473 : Rat) / 549755813888)
def q11EdgeS004G006082P06LogY : Rat := ((-92460152831 : Rat) / 2106563102721)
theorem q11EdgeS004G006082P06LogK_exact : logRed q11EdgeS004G006082P06LogArgument = q11EdgeS004G006082P06LogK := by
  have hBridge1 : q11EdgeS004G006082P06LogArgument = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (807833663373053028523586458213430001134481 : Int) * 3375922584068063163340942346948971715703921 + (-1479802599006374861068495361090353173764540 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P06LogArgument.num = (3375922584068063163340942346948971715703921 : Int) ∧ q11EdgeS004G006082P06LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (807833663373053028523586458213430001134481) (-1479802599006374861068495361090353173764540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3375922584068063163340942346948971715703921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3375922584068063163340942346948971715703921 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3375922584068063163340942346948971715703921 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3375922584068063163340942346948971715703921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (3375922584068063163340942346948971715703921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3685875278476624136807315581427496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685875278476624136807315581427496049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3375922584068063163340942346948971715703921 : Int) * 3 ≤ (4 : Int) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4615733361702307057206435284863069052888237 rfl
  have hBridge42 : (q11EdgeS004G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3685875278476624136807315581427496050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685875278476624136807315581427496049999999 rfl
  have hInt45 : (2 : Int) * 3685875278476624136807315581427496050000000 ≤ (3375922584068063163340942346948971715703921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2756017195250941216408195877991923047111763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3375922584068063163340942346948971715703921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G006082P06LogDown_exact : rdn (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK) = q11EdgeS004G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogArgument = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3375922584068063163340942346948971715703921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK) = N3.frac (3375922584068063163340942346948971715703921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3685875278476624136807315581427496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1007051474945 : Int) * 3685875278476624136807315581427496050000000 ≤ (3375922584068063163340942346948971715703921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1239383024388670816993492612340213125709696 rfl
  have hInt18 : (3375922584068063163340942346948971715703921 : Int) * 1099511627776 < ((1007051474945 : Int)+1) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2446492254087953319813822969087282924290303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK)) = N3.frac (1007051474945) 1099511627776 := root129_rdn_cert (1007051474945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P06LogDown = N3.frac (1007051474945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1007051474945 : Int) * 1099511627776 = (1007051474945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK)) = q11EdgeS004G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P06LogUp_exact : rup (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK) = q11EdgeS004G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogArgument = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3685875278476624136807315581427496050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3375922584068063163340942346948971715703921 : Int) * 1 * (3685875278476624136807315581427496050000000 : Int) = (3375922584068063163340942346948971715703921 : Int) * 1842937639238312068403657790713748025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK) = N3.frac (3375922584068063163340942346948971715703921) (3685875278476624136807315581427496050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3685875278476624136807315581427496050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1007051474946 : Int)-1) * 3685875278476624136807315581427496050000000 < (3375922584068063163340942346948971715703921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1239383024388670816993492612340213125709695 rfl
  have hInt18 : (3375922584068063163340942346948971715703921 : Int) * 1099511627776 ≤ (1007051474946 : Int) * 3685875278476624136807315581427496050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2446492254087953319813822969087282924290304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK)) = N3.frac (1007051474946) 1099511627776 := root129_rup_cert (1007051474946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P06LogUp = N3.frac (503525737473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1007051474946 : Int) * 549755813888 = (503525737473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P06LogArgument / pow2z q11EdgeS004G006082P06LogK)) = q11EdgeS004G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P06LogY_exact : logCoordinate q11EdgeS004G006082P06LogDown = q11EdgeS004G006082P06LogY := by
  have hBridge1 : q11EdgeS004G006082P06LogDown = N3.frac (1007051474945) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1007051474945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-92460152831 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P06LogDown - (1 : Rat)) = N3.frac (-92460152831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1007051474945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2106563102721 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P06LogDown + (1 : Rat)) = N3.frac (2106563102721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-92460152831 : Int) * 1099511627776 * (2106563102721 : Int) = (-92460152831 : Int) * 1099511627776 * (2106563102721 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P06LogDown - (1 : Rat)) / (q11EdgeS004G006082P06LogDown + (1 : Rat))) = N3.frac (-92460152831) (2106563102721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P06LogDown = ((q11EdgeS004G006082P06LogDown - (1 : Rat)) / (q11EdgeS004G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P06LogDown = N3.frac (-92460152831) (2106563102721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt23 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-92460152831 : Int) * 2106563102721 = (-92460152831 : Int) * 2106563102721 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P06LogDown = q11EdgeS004G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P06LogH0 : Rat := ((94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556 : Rat) / 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055)
def q11EdgeS004G006082P06LogH1 : Rat := ((7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541 : Rat) / 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855)
def q11EdgeS004G006082P06LogH2 : Rat := ((962581734908576565390090029308891991254725545803085164537220026227835150496 : Rat) / 4806285090882926298169537813005047682420646283549308090012826746753428377655)
def q11EdgeS004G006082P06LogH3 : Rat := ((30991586112988824190557994489590829153190788133713 : Rat) / 216616022701962388940075568520854474615010157486091)
def q11EdgeS004G006082P06LogH4 : Rat := ((5432292120217175252163700 : Rat) / 48813689163200790373642251)
def q11EdgeS004G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P06LogP1 : Rat := ((8548879861531877314561 : Rat) / 4437608105745526397603841)
def q11EdgeS004G006082P06LogP2 : Rat := ((73083346886905289847229483389786620942622721 : Rat) / 19692365700178398994552324410986770419546377953281)
def q11EdgeS004G006082P06LogP3 : Rat := ((624780752414813051270685102136270612434891279239690396309662740481 : Rat) / 87387001652416841784900687509182685134920841519078328909324122668244152321)
def q11EdgeS004G006082P06LogP4 : Rat := ((5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841 : Rat) / 387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961)
def q11EdgeS004G006082P06LogP5 : Rat := ((45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801 : Rat) / 1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201)
def q11EdgeS004G006082P06LogP6 : Rat := ((390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361 : Rat) / 7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041)
theorem q11EdgeS004G006082P06LogH6_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 6 0 = q11EdgeS004G006082P06LogH6 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P06LogH5_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 5 1 = q11EdgeS004G006082P06LogH5 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4437608105745526397603841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH6)) = q11EdgeS004G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 5 0 q11EdgeS004G006082P06LogH6 q11EdgeS004G006082P06LogH5 q11EdgeS004G006082P06LogH6_exact hBridge32
theorem q11EdgeS004G006082P06LogH4_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 4 2 = q11EdgeS004G006082P06LogH4 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH4 = N3.frac (5432292120217175252163700) (48813689163200790373642251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (1 : Int) * (48813689163200790373642251 : Int) = (8548879861531877314561 : Int) * 4437608105745526397603841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH5) = N3.frac (8548879861531877314561) (48813689163200790373642251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48813689163200790373642251 + (8548879861531877314561 : Int) * 9) * (48813689163200790373642251 : Int) = (5432292120217175252163700 : Int) * 9 * 48813689163200790373642251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH5)) = N3.frac (5432292120217175252163700) (48813689163200790373642251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5432292120217175252163700 : Int) * 48813689163200790373642251 = (5432292120217175252163700 : Int) * 48813689163200790373642251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH5)) = q11EdgeS004G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 4 1 q11EdgeS004G006082P06LogH5 q11EdgeS004G006082P06LogH4 q11EdgeS004G006082P06LogH5_exact hBridge32
theorem q11EdgeS004G006082P06LogH3_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 3 3 = q11EdgeS004G006082P06LogH3 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH3 = N3.frac (30991586112988824190557994489590829153190788133713) (216616022701962388940075568520854474615010157486091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH4 = N3.frac (5432292120217175252163700) (48813689163200790373642251) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48813689163200790373642251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (5432292120217175252163700 : Int) * (216616022701962388940075568520854474615010157486091 : Int) = (46440012708482913404341843754475636760765635700 : Int) * 4437608105745526397603841 * 48813689163200790373642251 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH4) = N3.frac (46440012708482913404341843754475636760765635700) (216616022701962388940075568520854474615010157486091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216616022701962388940075568520854474615010157486091 + (46440012708482913404341843754475636760765635700 : Int) * 7) * (216616022701962388940075568520854474615010157486091 : Int) = (30991586112988824190557994489590829153190788133713 : Int) * 7 * 216616022701962388940075568520854474615010157486091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH4)) = N3.frac (30991586112988824190557994489590829153190788133713) (216616022701962388940075568520854474615010157486091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30991586112988824190557994489590829153190788133713 : Int) * 216616022701962388940075568520854474615010157486091 = (30991586112988824190557994489590829153190788133713 : Int) * 216616022701962388940075568520854474615010157486091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH4)) = q11EdgeS004G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 3 2 q11EdgeS004G006082P06LogH4 q11EdgeS004G006082P06LogH3 q11EdgeS004G006082P06LogH4_exact hBridge32
theorem q11EdgeS004G006082P06LogH2_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 2 4 = q11EdgeS004G006082P06LogH2 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH2 = N3.frac (962581734908576565390090029308891991254725545803085164537220026227835150496) (4806285090882926298169537813005047682420646283549308090012826746753428377655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH3 = N3.frac (30991586112988824190557994489590829153190788133713) (216616022701962388940075568520854474615010157486091) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (216616022701962388940075568520854474615010157486091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (961257018176585259633907562601009536484129256709861618002565349350685675531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (30991586112988824190557994489590829153190788133713 : Int) * (961257018176585259633907562601009536484129256709861618002565349350685675531 : Int) = (264943346398261151236493341576490954119257818644709306930935375429894993 : Int) * 4437608105745526397603841 * 216616022701962388940075568520854474615010157486091 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH3) = N3.frac (264943346398261151236493341576490954119257818644709306930935375429894993) (961257018176585259633907562601009536484129256709861618002565349350685675531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (961257018176585259633907562601009536484129256709861618002565349350685675531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4806285090882926298169537813005047682420646283549308090012826746753428377655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 961257018176585259633907562601009536484129256709861618002565349350685675531 + (264943346398261151236493341576490954119257818644709306930935375429894993 : Int) * 5) * (4806285090882926298169537813005047682420646283549308090012826746753428377655 : Int) = (962581734908576565390090029308891991254725545803085164537220026227835150496 : Int) * 5 * 961257018176585259633907562601009536484129256709861618002565349350685675531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH3)) = N3.frac (962581734908576565390090029308891991254725545803085164537220026227835150496) (4806285090882926298169537813005047682420646283549308090012826746753428377655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4806285090882926298169537813005047682420646283549308090012826746753428377655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4806285090882926298169537813005047682420646283549308090012826746753428377655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (962581734908576565390090029308891991254725545803085164537220026227835150496 : Int) * 4806285090882926298169537813005047682420646283549308090012826746753428377655 = (962581734908576565390090029308891991254725545803085164537220026227835150496 : Int) * 4806285090882926298169537813005047682420646283549308090012826746753428377655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH3)) = q11EdgeS004G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 2 3 q11EdgeS004G006082P06LogH3 q11EdgeS004G006082P06LogH2 q11EdgeS004G006082P06LogH3_exact hBridge32
theorem q11EdgeS004G006082P06LogH1_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 1 5 = q11EdgeS004G006082P06LogH1 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH1 = N3.frac (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541) (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH2 = N3.frac (962581734908576565390090029308891991254725545803085164537220026227835150496) (4806285090882926298169537813005047682420646283549308090012826746753428377655) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4806285090882926298169537813005047682420646283549308090012826746753428377655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (962581734908576565390090029308891991254725545803085164537220026227835150496 : Int) * (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) = (8228995608638346264248532352982424392452546594665191154982941608567867133585609507650413767172256 : Int) * 4437608105745526397603841 * 4806285090882926298169537813005047682420646283549308090012826746753428377655 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH2) = N3.frac (8228995608638346264248532352982424392452546594665191154982941608567867133585609507650413767172256) (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 + (8228995608638346264248532352982424392452546594665191154982941608567867133585609507650413767172256 : Int) * 3) * (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) = (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541 : Int) * 3 * 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH2)) = N3.frac (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541) (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541 : Int) * 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 = (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541 : Int) * 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH2)) = q11EdgeS004G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 1 4 q11EdgeS004G006082P06LogH2 q11EdgeS004G006082P06LogH1 q11EdgeS004G006082P06LogH2_exact hBridge32
theorem q11EdgeS004G006082P06LogH0_exact : hsum (q11EdgeS004G006082P06LogY ^ 2) 0 6 = q11EdgeS004G006082P06LogH0 := by
  have hBridge1 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt2 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge6 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge8 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P06LogH0 = N3.frac (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556) (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P06LogH1 = N3.frac (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541) (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855) := rfl
  have hInt19 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8548879861531877314561 : Int) * (7117698888217287598443510282536280531432196143677192993544819951624803987097778647891658548442696541 : Int) * (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) = (60848352685928602712897606253036371809540666364795320103679259814385424477235158394092382074039282305107321565820523633501 : Int) * 4437608105745526397603841 * 21328409677825947756537785250549894321119230791247583407169511030048708359892579115152024404026572855 := rfl
  have hBridge23 : ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH1) = N3.frac (60848352685928602712897606253036371809540666364795320103679259814385424477235158394092382074039282305107321565820523633501) (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 + (60848352685928602712897606253036371809540666364795320103679259814385424477235158394092382074039282305107321565820523633501 : Int) * 1) * (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) = (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556 : Int) * 1 * 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH1)) = N3.frac (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556) (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556 : Int) * 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 = (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556 : Int) * 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P06LogY ^ 2) * q11EdgeS004G006082P06LogH1)) = q11EdgeS004G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 0 5 q11EdgeS004G006082P06LogH1 q11EdgeS004G006082P06LogH0 q11EdgeS004G006082P06LogH1_exact hBridge32
theorem q11EdgeS004G006082P06LogP0_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P06LogP0 := by
  have hBridge1 : q11EdgeS004G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P06LogP1_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P06LogP1 := by
  have hBridge1 : q11EdgeS004G006082P06LogP1 = N3.frac (8548879861531877314561) (4437608105745526397603841) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8548879861531877314561 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 1 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP0 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8548879861531877314561 : Int) * 4437608105745526397603841 = (8548879861531877314561 : Int) * 4437608105745526397603841 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP0 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 0 q11EdgeS004G006082P06LogP0 q11EdgeS004G006082P06LogP1 q11EdgeS004G006082P06LogP0_exact hBridge19
theorem q11EdgeS004G006082P06LogP2_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P06LogP2 := by
  have hBridge1 : q11EdgeS004G006082P06LogP2 = N3.frac (73083346886905289847229483389786620942622721) (19692365700178398994552324410986770419546377953281) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP1 = N3.frac (8548879861531877314561) (4437608105745526397603841) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19692365700178398994552324410986770419546377953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8548879861531877314561 : Int) * (8548879861531877314561 : Int) * (19692365700178398994552324410986770419546377953281 : Int) = (73083346886905289847229483389786620942622721 : Int) * 4437608105745526397603841 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP1 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (73083346886905289847229483389786620942622721) (19692365700178398994552324410986770419546377953281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19692365700178398994552324410986770419546377953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19692365700178398994552324410986770419546377953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73083346886905289847229483389786620942622721 : Int) * 19692365700178398994552324410986770419546377953281 = (73083346886905289847229483389786620942622721 : Int) * 19692365700178398994552324410986770419546377953281 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP1 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 1 q11EdgeS004G006082P06LogP1 q11EdgeS004G006082P06LogP2 q11EdgeS004G006082P06LogP1_exact hBridge19
theorem q11EdgeS004G006082P06LogP3_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P06LogP3 := by
  have hBridge1 : q11EdgeS004G006082P06LogP3 = N3.frac (624780752414813051270685102136270612434891279239690396309662740481) (87387001652416841784900687509182685134920841519078328909324122668244152321) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP2 = N3.frac (73083346886905289847229483389786620942622721) (19692365700178398994552324410986770419546377953281) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (19692365700178398994552324410986770419546377953281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87387001652416841784900687509182685134920841519078328909324122668244152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73083346886905289847229483389786620942622721 : Int) * (8548879861531877314561 : Int) * (87387001652416841784900687509182685134920841519078328909324122668244152321 : Int) = (624780752414813051270685102136270612434891279239690396309662740481 : Int) * 19692365700178398994552324410986770419546377953281 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP2 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (624780752414813051270685102136270612434891279239690396309662740481) (87387001652416841784900687509182685134920841519078328909324122668244152321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87387001652416841784900687509182685134920841519078328909324122668244152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87387001652416841784900687509182685134920841519078328909324122668244152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (624780752414813051270685102136270612434891279239690396309662740481 : Int) * 87387001652416841784900687509182685134920841519078328909324122668244152321 = (624780752414813051270685102136270612434891279239690396309662740481 : Int) * 87387001652416841784900687509182685134920841519078328909324122668244152321 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP2 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 2 q11EdgeS004G006082P06LogP2 q11EdgeS004G006082P06LogP3 q11EdgeS004G006082P06LogP2_exact hBridge19
theorem q11EdgeS004G006082P06LogP4_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P06LogP4 := by
  have hBridge1 : q11EdgeS004G006082P06LogP4 = N3.frac (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841) (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP3 = N3.frac (624780752414813051270685102136270612434891279239690396309662740481) (87387001652416841784900687509182685134920841519078328909324122668244152321) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (87387001652416841784900687509182685134920841519078328909324122668244152321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (624780752414813051270685102136270612434891279239690396309662740481 : Int) * (8548879861531877314561 : Int) * (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 : Int) = (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841 : Int) * 87387001652416841784900687509182685134920841519078328909324122668244152321 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP3 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841) (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841 : Int) * 387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 = (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841 : Int) * 387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP3 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 3 q11EdgeS004G006082P06LogP3 q11EdgeS004G006082P06LogP4 q11EdgeS004G006082P06LogP3_exact hBridge19
theorem q11EdgeS004G006082P06LogP5_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P06LogP5 := by
  have hBridge1 : q11EdgeS004G006082P06LogP5 = N3.frac (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801) (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP4 = N3.frac (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841) (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5341175592191729120871712110952198317117687848434169407946789019634335596123634145443841 : Int) * (8548879861531877314561 : Int) * (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 : Int) = (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801 : Int) * 387789266869562686482505186373634442202167832568137880130354746000885606543501438457309534618664961 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP4 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801) (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801 : Int) * 1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 = (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801 : Int) * 1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP4 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 4 q11EdgeS004G006082P06LogP4 q11EdgeS004G006082P06LogP5 q11EdgeS004G006082P06LogP4_exact hBridge19
theorem q11EdgeS004G006082P06LogP6_exact : (q11EdgeS004G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P06LogP6 := by
  have hBridge1 : q11EdgeS004G006082P06LogP6 = N3.frac (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361) (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041) := rfl
  have hBridge2 : q11EdgeS004G006082P06LogP5 = N3.frac (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801) (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201) := rfl
  have hBridge3 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hInt4 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge8 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge10 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge9.trans hBridge8
  have hInt11 : (1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45661068456993472062761110194953433339849048931911350526477226023059182598362717931172486842008815244517068801 : Int) * (8548879861531877314561 : Int) * (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 : Int) = (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361 : Int) * 1720856793981486490499038553070902056322725618109780346641602994337324514568966963612772504035795382970609209018144785715201 * 4437608105745526397603841 := rfl
  have hBridge15 : (q11EdgeS004G006082P06LogP5 * (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361) (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361 : Int) * 7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 = (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361 : Int) * 7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 := rfl
  have hBridge19 : (q11EdgeS004G006082P06LogP5 * (q11EdgeS004G006082P06LogY ^ 2)) = q11EdgeS004G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06LogY ^ 2) 5 q11EdgeS004G006082P06LogP5 q11EdgeS004G006082P06LogP6 q11EdgeS004G006082P06LogP5_exact hBridge19
def q11EdgeS004G006082P06LogPositive : QI := ⟨((166385742123 : Rat) / 274877906944), ((332771484247 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P06LogPositive_exact : logPos q11EdgeS004G006082P06LogArgument q11EdgeS004G006082P06LogK = q11EdgeS004G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P06LogArgument q11EdgeS004G006082P06LogK q11EdgeS004G006082P06LogDown q11EdgeS004G006082P06LogUp q11EdgeS004G006082P06LogY q11EdgeS004G006082P06LogH0 q11EdgeS004G006082P06LogP6 q11EdgeS004G006082P06LogPositive
    q11EdgeS004G006082P06LogDown_exact q11EdgeS004G006082P06LogUp_exact q11EdgeS004G006082P06LogY_exact q11EdgeS004G006082P06LogH0_exact q11EdgeS004G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06LogDown = N3.frac (1007051474945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P06LogUp = N3.frac (503525737473) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P06LogY = N3.frac (-92460152831) (2106563102721) := rfl
  have hBridge7 : q11EdgeS004G006082P06LogH0 = N3.frac (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556) (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055) := rfl
  have hBridge8 : q11EdgeS004G006082P06LogP6 = N3.frac (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361) (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1007051474945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007051474944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2106563102721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2106563102720 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-92460152831 : Int) * 1 < (0 : Int) * 2106563102721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92460152830 rfl
  have hBridge16 : q11EdgeS004G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082P06LogY) = N3.frac (92460152831) (2106563102721) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-92460152831) (2106563102721))
  have hInt18 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-92460152831 : Int) * (94707972021667685580160018025152649469559449662402714385391843948367233725770418157096580104042785345688613817563783737969556 : Int) * (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) = (-8756713567437466252235650168041328772060037798026006326742572125286936903197430406023927163647229814025296400508485796503297605385213036 : Int) * 2106563102721 * 94647123668981756977447120418899613097749908996037919065288164688552848301293182998702487721968746063383506495997963214336055 := rfl
  have hBridge22 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0) = N3.frac (-8756713567437466252235650168041328772060037798026006326742572125286936903197430406023927163647229814025296400508485796503297605385213036) (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8756713567437466252235650168041328772060037798026006326742572125286936903197430406023927163647229814025296400508485796503297605385213036 : Int) * (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) = (-17513427134874932504471300336082657544120075596052012653485144250573873806394860812047854327294459628050592801016971593006595210770426072 : Int) * 1 * 199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) = N3.frac (-17513427134874932504471300336082657544120075596052012653485144250573873806394860812047854327294459628050592801016971593006595210770426072) (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16086743976929985985753279585071253390990040859950013018193483434684717867140932164161965202195419469791336861827421398443622170780063368553474958678561785538561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92460152831 : Int) * (390350988588019924396696254840287946653200334493266342168127799278613228230934034797412961529589793359937516278563253794203156111361 : Int) * (16086743976929985985753279585071253390990040859950013018193483434684717867140932164161965202195419469791336861827421398443622170780063368553474958678561785538561 : Int) = (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 2106563102721 * 7636488057799503836595651773115405333143366533130155313907440430121733574835567520875299666026490769981329055231350553495937204405421435211849687041 := rfl
  have hBridge32 : ((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) = N3.frac (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991) (16086743976929985985753279585071253390990040859950013018193483434684717867140932164161965202195419469791336861827421398443622170780063368553474958678561785538561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2106563102721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-92460152831 : Int) * (-92460152831 : Int) * (4437608105745526397603841 : Int) = (8548879861531877314561 : Int) * 2106563102721 * 2106563102721 := rfl
  have hBridge37 : (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) = N3.frac (8548879861531877314561) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082P06LogY ^ 2) = (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogY) := pow_two q11EdgeS004G006082P06LogY
  have hBridge39 : (q11EdgeS004G006082P06LogY ^ 2) = N3.frac (8548879861531877314561) (4437608105745526397603841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4437608105745526397603841 - (8548879861531877314561 : Int) * 1) * (4437608105745526397603841 : Int) = (4429059225883994520289280 : Int) * 1 * 4437608105745526397603841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2)) = N3.frac (4429059225883994520289280) (4437608105745526397603841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16086743976929985985753279585071253390990040859950013018193483434684717867140932164161965202195419469791336861827421398443622170780063368553474958678561785538561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4437608105745526397603841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16055753488733441700560717658544599174164620668243350756910405977662081783384686380642317857366097711402075427975605893661530067210528634927551608386497680506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4429059225883994520289280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 4437608105745526397603841 * (16055753488733441700560717658544599174164620668243350756910405977662081783384686380642317857366097711402075427975605893661530067210528634927551608386497680506880 : Int) = (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 16086743976929985985753279585071253390990040859950013018193483434684717867140932164161965202195419469791336861827421398443622170780063368553474958678561785538561 * (4429059225883994520289280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))) = N3.frac (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991) (16055753488733441700560717658544599174164620668243350756910405977662081783384686380642317857366097711402075427975605893661530067210528634927551608386497680506880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16055753488733441700560717658544599174164620668243350756910405977662081783384686380642317857366097711402075427975605893661530067210528634927551608386497680506880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * (8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 : Int) = (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 1 * 16055753488733441700560717658544599174164620668243350756910405977662081783384686380642317857366097711402075427975605893661530067210528634927551608386497680506880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2)))) = N3.frac (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991) (8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((503525737473 : Int) * 1099511627776 - (1007051474945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1007051474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1007051474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1007051474945 : Int) = (1 : Int) * 1099511627776 * (1007051474945 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) / q11EdgeS004G006082P06LogDown) = N3.frac (1) (1007051474945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17513427134874932504471300336082657544120075596052012653485144250573873806394860812047854327294459628050592801016971593006595210770426072 : Int) * 8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 - (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655) * (88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840 : Int) = (-7756800602856491661900631880600012182064168196567051124222244190838734306339400012945191799523556236311353895850205152335022705471123462436945163937366298953717 : Int) * 199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 * 8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) = N3.frac (-7756800602856491661900631880600012182064168196567051124222244190838734306339400012945191799523556236311353895850205152335022705471123462436945163937366298953717) (88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7756800602856491661900631880600012182064168196567051124222244190838734306339400012945191799523556236311353895850205152335022705471123462436945163937366298953717 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840) * (8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000 : Int) = (5097646793440771810241156928137498116707906757433166327944063138716313308068667264577160308926120880917753388407698393234874018475996119447733949593047928748590816630485298203 : Int) * 88306644188033929353083947121995295457905413675338429163007232877141449808615775093532748215513537412711414853865832415138415369657907492101533846125737242787840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogK : Rat) * L2.lo)) = N3.frac (5097646793440771810241156928137498116707906757433166327944063138716313308068667264577160308926120880917753388407698393234874018475996119447733949593047928748590816630485298203) (8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17513427134874932504471300336082657544120075596052012653485144250573873806394860812047854327294459628050592801016971593006595210770426072 : Int) * 8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 + (36091912062580259105391601194018347043602077882507726937253436218440270631970444619248274546446195822797531747726508814912664435918989715412991 : Int) * 199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655) * (5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856 : Int) = (-517120040190432724525237766922287457563262795210894410998435385044582779117586880483949193078251640856620924935593136719288283699195302290555171581306170657861 : Int) * 199380138499748407325156996811344082215822498558389028881941716376277518748954201814432759452771888901870913971546128158088182368778905655 * 8027876744366720850280358829272299587082310334121675378455202988831040891692343190321158928683048855701037713987802946830765033605264317463775804193248840253440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) = N3.frac (-517120040190432724525237766922287457563262795210894410998435385044582779117586880483949193078251640856620924935593136719288283699195302290555171581306170657861) (5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1007051474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-517120040190432724525237766922287457563262795210894410998435385044582779117586880483949193078251640856620924935593136719288283699195302290555171581306170657861 : Int) * 1007051474945 + (1 : Int) * 5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856) * (29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280 : Int) = (-2585600200922934185209113808224164374259141099598532885881161227286081413734009040986255699586636634144969068603070974562750279253500531978583159496106722426201 : Int) * 5887109612535595290205596474799686363860360911689228610867148858476096653907718339568849881034235827514094323591055494342561024643860499473435589741715816185856 * 1007051474945 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) / q11EdgeS004G006082P06LogDown)) = N3.frac (-2585600200922934185209113808224164374259141099598532885881161227286081413734009040986255699586636634144969068603070974562750279253500531978583159496106722426201) (29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2585600200922934185209113808224164374259141099598532885881161227286081413734009040986255699586636634144969068603070974562750279253500531978583159496106722426201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280) * (2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000 : Int) = (1699215597816378165032574678131822116880128517332580754500688089373327825149360929459767997471409587773072599038645848271242646234491627005787049614699754350091272202727103479 : Int) * 29435548062677976451027982373998431819301804558446143054335744292380483269538591697844249405171179137570471617955277471712805123219302497367177948708579080929280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) / q11EdgeS004G006082P06LogDown)) + ((q11EdgeS004G006082P06LogK : Rat) * L2.hi)) = N3.frac (1699215597816378165032574678131822116880128517332580754500688089373327825149360929459767997471409587773072599038645848271242646234491627005787049614699754350091272202727103479) (2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (665542968492 : Int) * 8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000 ≤ (5097646793440771810241156928137498116707906757433166327944063138716313308068667264577160308926120880917753388407698393234874018475996119447733949593047928748590816630485298203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869250309959335512814769346656882474230371042727792459207284599809291363687798898963944879319918844201752118413676517302764798672924317909080043111699331550021732017297686528 rfl
  have hInt115 : (5097646793440771810241156928137498116707906757433166327944063138716313308068667264577160308926120880917753388407698393234874018475996119447733949593047928748590816630485298203 : Int) * 1099511627776 < ((665542968492 : Int)+1) * 8421577853015320716198343956183938546934644095929949680615161216463227253781869420388483830977777234336034284006674996866075074163237332544473061192105984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7552327543055985203383574609527056072704273053202157221407876616653935890094070521424538951657858390134282165592998479563310275490313014635393018080406652449978267982702313471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogK : Rat) * L2.lo))) = N3.frac (665542968492) 1099511627776 := root129_rdn_cert (665542968492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((665542968494 : Int)-1) * 2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000 < (1699215597816378165032574678131822116880128517332580754500688089373327825149360929459767997471409587773072599038645848271242646234491627005787049614699754350091272202727103479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547513898721939627231011484024220337864971666444581143355975102432534293694867822940497455290885851597032283188625256756905020799693865123982546433270969791178612508882632703 rfl
  have hInt119 : (1699215597816378165032574678131822116880128517332580754500688089373327825149360929459767997471409587773072599038645848271242646234491627005787049614699754350091272202727103479 : Int) * 1099511627776 ≤ (665542968494 : Int) * 2807192617671773572066114652061312848978214698643316560205053738821075751260623140129494610325925744778678094668891665622025024721079110848157687064035328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2259678718949833944835103168037092511113243032198735416849078636388541457565755317188997155035039893181645811480266408865120003921385245724175140630764358208821387491117367296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) / q11EdgeS004G006082P06LogDown)) + ((q11EdgeS004G006082P06LogK : Rat) * L2.hi))) = N3.frac (665542968494) 1099511627776 := root129_rup_cert (665542968494 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082P06LogPositive.lo = N3.frac (166385742123) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G006082P06LogPositive.hi = N3.frac (332771484247) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (665542968492 : Int) * 274877906944 = (166385742123 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogK : Rat) * L2.lo))) = q11EdgeS004G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (665542968494 : Int) * 549755813888 = (332771484247 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082P06LogY * q11EdgeS004G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P06LogY) * q11EdgeS004G006082P06LogP6) / ((1 : Rat) - (q11EdgeS004G006082P06LogY ^ 2))))) + ((q11EdgeS004G006082P06LogUp - q11EdgeS004G006082P06LogDown) / q11EdgeS004G006082P06LogDown)) + ((q11EdgeS004G006082P06LogK : Rat) * L2.hi))) = q11EdgeS004G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082P06LogValue : QI := ⟨((166385742123 : Rat) / 274877906944), ((332771484247 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P06LogValue_exact : logI q11EdgeS004G006082P06LogArgument = q11EdgeS004G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P06LogArgument q11EdgeS004G006082P06LogK q11EdgeS004G006082P06LogPositive q11EdgeS004G006082P06LogValue q11EdgeS004G006082P06LogK_exact q11EdgeS004G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06LogArgument = N3.frac (3375922584068063163340942346948971715703921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (3375922584068063163340942346948971715703921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3375922584068063163340942346948971715703920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P06LogPositive.lo = N3.frac (166385742123) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G006082P06LogPositive.hi = N3.frac (332771484247) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G006082P06LogValue.lo = N3.frac (166385742123) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G006082P06LogValue.hi = N3.frac (332771484247) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (166385742123 : Int) * 274877906944 = (166385742123 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G006082P06LogPositive.lo = q11EdgeS004G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (332771484247 : Int) * 549755813888 = (332771484247 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G006082P06LogPositive.hi = q11EdgeS004G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P06AtanMagnitude : Rat := ((544765946137719166387 : Rat) / 279879569225000000000)
def q11EdgeS004G006082P06AtanReduced : Rat := ((279879569225000000000 : Rat) / 544765946137719166387)
def q11EdgeS004G006082P06AtanRatio : Rat := ((14993192312280833613 : Rat) / 1369411461500438332774)
def q11EdgeS004G006082P06AtanDown : Rat := ((188096193 : Rat) / 17179869184)
def q11EdgeS004G006082P06AtanUp : Rat := ((12038156353 : Rat) / 1099511627776)
def q11EdgeS004G006082P06AtanIndex : Nat := 2
theorem q11EdgeS004G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P06AtanArgument = q11EdgeS004G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P06AtanArgument = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (0 : Int) * 279879569225000000000 ≤ (544765946137719166387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544765946137719166387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P06AtanMagnitude = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (544765946137719166387 : Int) * 279879569225000000000 = (544765946137719166387 : Int) * 279879569225000000000 := rfl
  have hBridge11 : q11EdgeS004G006082P06AtanArgument = q11EdgeS004G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P06AtanMagnitude = q11EdgeS004G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P06AtanMagnitude = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (1 : Int) * 279879569225000000000 < (544765946137719166387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264886376912719166386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 279879569225000000000 * (544765946137719166387 : Int) = (279879569225000000000 : Int) * 1 * (544765946137719166387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P06AtanMagnitude) = N3.frac (279879569225000000000) (544765946137719166387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P06AtanReduced = N3.frac (279879569225000000000) (544765946137719166387) := rfl
  have hInt14 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279879569225000000000 : Int) * 544765946137719166387 = (279879569225000000000 : Int) * 544765946137719166387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P06AtanMagnitude) = q11EdgeS004G006082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P06AtanIndex_exact : atIdx q11EdgeS004G006082P06AtanReduced = q11EdgeS004G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P06AtanReduced = N3.frac (279879569225000000000) (544765946137719166387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (544765946137719166387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544765946137719166386 rfl
  have hInt12 : (1 : Int) * 544765946137719166387 ≤ (279879569225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1694270607662280833613 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (544765946137719166387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544765946137719166386 rfl
  have hInt24 : (3 : Int) * 544765946137719166387 ≤ (279879569225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 604738715386842500839 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (544765946137719166387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544765946137719166386 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (279879569225000000000 : Int) * 8 < (5 : Int) * 544765946137719166387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484793176888595831934 rfl
  have hBridge37 : q11EdgeS004G006082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G006082P06AtanIndex]
theorem q11EdgeS004G006082P06AtanRatio_exact : (q11EdgeS004G006082P06AtanReduced - (q11EdgeS004G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P06AtanReduced * ((q11EdgeS004G006082P06AtanIndex : Rat) / 4)) = q11EdgeS004G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P06AtanReduced = N3.frac (279879569225000000000) (544765946137719166387) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G006082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1089531892275438332774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((279879569225000000000 : Int) * 2 - (1 : Int) * 544765946137719166387) * (1089531892275438332774 : Int) = (14993192312280833613 : Int) * 544765946137719166387 * 2 := rfl
  have hBridge16 : (q11EdgeS004G006082P06AtanReduced - ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (14993192312280833613) (1089531892275438332774) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279879569225000000000 : Int) * (1 : Int) * (544765946137719166387 : Int) = (139939784612500000000 : Int) * 544765946137719166387 * 2 := rfl
  have hBridge22 : (q11EdgeS004G006082P06AtanReduced * ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (139939784612500000000) (544765946137719166387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 544765946137719166387 + (139939784612500000000 : Int) * 1) * (544765946137719166387 : Int) = (684705730750219166387 : Int) * 1 * 544765946137719166387 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P06AtanReduced * ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (684705730750219166387) (544765946137719166387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089531892275438332774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (544765946137719166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1369411461500438332774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (684705730750219166387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14993192312280833613 : Int) * 544765946137719166387 * (1369411461500438332774 : Int) = (14993192312280833613 : Int) * 1089531892275438332774 * (684705730750219166387 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P06AtanReduced - ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P06AtanReduced * ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14993192312280833613) (1369411461500438332774) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P06AtanRatio = N3.frac (14993192312280833613) (1369411461500438332774) := rfl
  have hInt35 : (1369411461500438332774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1369411461500438332774 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14993192312280833613 : Int) * 1369411461500438332774 = (14993192312280833613 : Int) * 1369411461500438332774 := rfl
  have hBridge38 : ((q11EdgeS004G006082P06AtanReduced - ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P06AtanReduced * ((q11EdgeS004G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P06AtanDown_exact : rdn q11EdgeS004G006082P06AtanRatio = q11EdgeS004G006082P06AtanDown := by
  have hBridge1 : q11EdgeS004G006082P06AtanRatio = N3.frac (14993192312280833613) (1369411461500438332774) := rfl
  have hInt2 : 0 < (1369411461500438332774 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12038156352 : Int) * 1369411461500438332774 ≤ (14993192312280833613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1071403514608227354240 rfl
  have hInt4 : (14993192312280833613 : Int) * 1099511627776 < ((12038156352 : Int)+1) * 1369411461500438332774 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298007946892210978533 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P06AtanRatio) = N3.frac (12038156352) 1099511627776 := root129_rdn_cert (12038156352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12038156352 : Int) * 17179869184 = (188096193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P06AtanRatio) = q11EdgeS004G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P06AtanUp_exact : rup q11EdgeS004G006082P06AtanRatio = q11EdgeS004G006082P06AtanUp := by
  have hBridge1 : q11EdgeS004G006082P06AtanRatio = N3.frac (14993192312280833613) (1369411461500438332774) := rfl
  have hInt2 : 0 < (1369411461500438332774 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12038156353 : Int)-1) * 1369411461500438332774 < (14993192312280833613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071403514608227354239 rfl
  have hInt4 : (14993192312280833613 : Int) * 1099511627776 ≤ (12038156353 : Int) * 1369411461500438332774 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298007946892210978534 rfl
  have hBridge5 : (rup q11EdgeS004G006082P06AtanRatio) = N3.frac (12038156353) 1099511627776 := root129_rup_cert (12038156353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P06AtanUp = N3.frac (12038156353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12038156353 : Int) * 1099511627776 = (12038156353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P06AtanRatio) = q11EdgeS004G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P06AtanH0 : Rat := ((862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917 : Rat) / (385 * 2 ^ 340))
def q11EdgeS004G006082P06AtanH1 : Rat := ((2921381775215463619980041021894522682638963943802647284184025918838461056303344559721 : Rat) / (1155 * 2 ^ 272))
def q11EdgeS004G006082P06AtanH2 : Rat := ((1979578173680756878820679265822926525907170099546748925583455837 : Rat) / (385 * 2 ^ 204))
def q11EdgeS004G006082P06AtanH3 : Rat := ((958145813603506570816612371738537219652871 : Rat) / (77 * 2 ^ 136))
def q11EdgeS004G006082P06AtanH4 : Rat := ((3246308535372491245175 : Rat) / (99 * 2 ^ 68))
def q11EdgeS004G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P06AtanP1 : Rat := ((35380177821093249 : Rat) / (1 * 2 ^ 68))
def q11EdgeS004G006082P06AtanP2 : Rat := ((1251756982652178640444269553376001 : Rat) / (1 * 2 ^ 136))
def q11EdgeS004G006082P06AtanP3 : Rat := ((44287384635029217578851612244941953945456579717249 : Rat) / (1 * 2 ^ 204))
def q11EdgeS004G006082P06AtanP4 : Rat := ((1566895543618486657800100969708597672403674917694191401536482752001 : Rat) / (1 * 2 ^ 272))
def q11EdgeS004G006082P06AtanP5 : Rat := ((55437042960300631178430429242397921817513080106252001367570038038696699049962341249 : Rat) / (1 * 2 ^ 340))
def q11EdgeS004G006082P06AtanP6 : Rat := ((1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS004G006082P06AtanH6_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 6 0 = q11EdgeS004G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P06AtanH5_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 5 1 = q11EdgeS004G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-35380177821093249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH6)) = q11EdgeS004G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 5 0 q11EdgeS004G006082P06AtanH6 q11EdgeS004G006082P06AtanH5 q11EdgeS004G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ab8d18e0f9a3ac1 : q11EdgeS004G006082P06AtanH4 = N3.frac (3246308535372491245175) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanH4_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 4 2 = q11EdgeS004G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH4 = N3.frac (3246308535372491245175) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_0ab8d18e0f9a3ac1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35380177821093249 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-35380177821093249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH5) = N3.frac (-35380177821093249) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-35380177821093249 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246308535372491245175 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH5)) = N3.frac (3246308535372491245175) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246308535372491245175 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246308535372491245175 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH5)) = q11EdgeS004G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 4 1 q11EdgeS004G006082P06AtanH5 q11EdgeS004G006082P06AtanH4 q11EdgeS004G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa4fd34651cf0e1c : q11EdgeS004G006082P06AtanH3 = N3.frac (958145813603506570816612371738537219652871) (((77 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanH3_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 3 3 = q11EdgeS004G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH3 = N3.frac (958145813603506570816612371738537219652871) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_aa4fd34651cf0e1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH4 = N3.frac (3246308535372491245175) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_0ab8d18e0f9a3ac1
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-35380177821093249 : Int) * (3246308535372491245175 : Int) * (((11 * 2 ^ 136 : Nat) : Int) : Int) = (-12761663693734613750074684188866258175 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH4) = N3.frac (-12761663693734613750074684188866258175) (((11 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 136 : Nat) : Int) + (-12761663693734613750074684188866258175 : Int) * 7) * (((77 * 2 ^ 136 : Nat) : Int) : Int) = (958145813603506570816612371738537219652871 : Int) * 7 * ((11 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH4)) = N3.frac (958145813603506570816612371738537219652871) (((77 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (958145813603506570816612371738537219652871 : Int) * ((77 * 2 ^ 136 : Nat) : Int) = (958145813603506570816612371738537219652871 : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH4)) = q11EdgeS004G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 3 2 q11EdgeS004G006082P06AtanH4 q11EdgeS004G006082P06AtanH3 q11EdgeS004G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf2d3a6781705077 : q11EdgeS004G006082P06AtanH2 = N3.frac (1979578173680756878820679265822926525907170099546748925583455837) (((385 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanH2_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 2 4 = q11EdgeS004G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH2 = N3.frac (1979578173680756878820679265822926525907170099546748925583455837) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_bf2d3a6781705077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH3 = N3.frac (958145813603506570816612371738537219652871) (((77 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_aa4fd34651cf0e1c
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-35380177821093249 : Int) * (958145813603506570816612371738537219652871 : Int) * (((77 * 2 ^ 204 : Nat) : Int) : Int) = (-33899369263828129403606388277160080036797758730369501567879 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((77 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH3) = N3.frac (-33899369263828129403606388277160080036797758730369501567879) (((77 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 204 : Nat) : Int) + (-33899369263828129403606388277160080036797758730369501567879 : Int) * 5) * (((385 * 2 ^ 204 : Nat) : Int) : Int) = (1979578173680756878820679265822926525907170099546748925583455837 : Int) * 5 * ((77 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH3)) = N3.frac (1979578173680756878820679265822926525907170099546748925583455837) (((385 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (1979578173680756878820679265822926525907170099546748925583455837 : Int) * ((385 * 2 ^ 204 : Nat) : Int) = (1979578173680756878820679265822926525907170099546748925583455837 : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH3)) = q11EdgeS004G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 2 3 q11EdgeS004G006082P06AtanH3 q11EdgeS004G006082P06AtanH2 q11EdgeS004G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cabd45d52a924beb : q11EdgeS004G006082P06AtanH1 = N3.frac (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721) (((1155 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanH1_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 1 5 = q11EdgeS004G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH1 = N3.frac (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_cabd45d52a924beb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH2 = N3.frac (1979578173680756878820679265822926525907170099546748925583455837) (((385 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_bf2d3a6781705077
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-35380177821093249 : Int) * (1979578173680756878820679265822926525907170099546748925583455837 : Int) * (((385 * 2 ^ 272 : Nat) : Int) : Int) = (-70037827795580194143662138095016017906072163536472566194195998479322122850344413 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((385 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH2) = N3.frac (-70037827795580194143662138095016017906072163536472566194195998479322122850344413) (((385 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 272 : Nat) : Int) + (-70037827795580194143662138095016017906072163536472566194195998479322122850344413 : Int) * 3) * (((1155 * 2 ^ 272 : Nat) : Int) : Int) = (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721 : Int) * 3 * ((385 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH2)) = N3.frac (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721) (((1155 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) = (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721 : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH2)) = q11EdgeS004G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 1 4 q11EdgeS004G006082P06AtanH2 q11EdgeS004G006082P06AtanH1 q11EdgeS004G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d62b5ba299197ffb : q11EdgeS004G006082P06AtanH0 = N3.frac (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917) (((385 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanH0_exact : hsum (-q11EdgeS004G006082P06AtanDown ^ 2) 0 6 = q11EdgeS004G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge8 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (-35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P06AtanH0 = N3.frac (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_d62b5ba299197ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P06AtanH1 = N3.frac (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721) (((1155 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_cabd45d52a924beb
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-35380177821093249 : Int) * (2921381775215463619980041021894522682638963943802647284184025918838461056303344559721 : Int) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (-34453002230141389797669095530867428554311712073526170864589736984260180726300530365000388241596807843 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1155 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH1) = N3.frac (-34453002230141389797669095530867428554311712073526170864589736984260180726300530365000388241596807843) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 340 : Nat) : Int) + (-34453002230141389797669095530867428554311712073526170864589736984260180726300530365000388241596807843 : Int) * 1) * (((385 * 2 ^ 340 : Nat) : Int) : Int) = (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917 : Int) * 1 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH1)) = N3.frac (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917) (((385 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917 : Int) * ((385 * 2 ^ 340 : Nat) : Int) = (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917 : Int) * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P06AtanDown ^ 2)) * q11EdgeS004G006082P06AtanH1)) = q11EdgeS004G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P06AtanDown ^ 2) 0 5 q11EdgeS004G006082P06AtanH1 q11EdgeS004G006082P06AtanH0 q11EdgeS004G006082P06AtanH1_exact hBridge33
theorem q11EdgeS004G006082P06AtanP0_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50e3e1f9f423b4b8 : q11EdgeS004G006082P06AtanP1 = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP1_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP1 = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_50e3e1f9f423b4b8
  have hBridge2 : q11EdgeS004G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP0 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35380177821093249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (35380177821093249 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP0 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 0 q11EdgeS004G006082P06AtanP0 q11EdgeS004G006082P06AtanP1 q11EdgeS004G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed08960271916135 : q11EdgeS004G006082P06AtanP2 = N3.frac (1251756982652178640444269553376001) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP2_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP2 = N3.frac (1251756982652178640444269553376001) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ed08960271916135
  have hBridge2 : q11EdgeS004G006082P06AtanP1 = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_50e3e1f9f423b4b8
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35380177821093249 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (1251756982652178640444269553376001 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP1 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (1251756982652178640444269553376001) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1251756982652178640444269553376001 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (1251756982652178640444269553376001 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP1 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 1 q11EdgeS004G006082P06AtanP1 q11EdgeS004G006082P06AtanP2 q11EdgeS004G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_22c9bd55a8d531b3 : q11EdgeS004G006082P06AtanP3 = N3.frac (44287384635029217578851612244941953945456579717249) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP3_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP3 = N3.frac (44287384635029217578851612244941953945456579717249) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_22c9bd55a8d531b3
  have hBridge2 : q11EdgeS004G006082P06AtanP2 = N3.frac (1251756982652178640444269553376001) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_ed08960271916135
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1251756982652178640444269553376001 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (44287384635029217578851612244941953945456579717249 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP2 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (44287384635029217578851612244941953945456579717249) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44287384635029217578851612244941953945456579717249 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (44287384635029217578851612244941953945456579717249 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP2 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 2 q11EdgeS004G006082P06AtanP2 q11EdgeS004G006082P06AtanP3 q11EdgeS004G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b134703ad16e922c : q11EdgeS004G006082P06AtanP4 = N3.frac (1566895543618486657800100969708597672403674917694191401536482752001) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP4_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP4 = N3.frac (1566895543618486657800100969708597672403674917694191401536482752001) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_b134703ad16e922c
  have hBridge2 : q11EdgeS004G006082P06AtanP3 = N3.frac (44287384635029217578851612244941953945456579717249) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_22c9bd55a8d531b3
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44287384635029217578851612244941953945456579717249 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (1566895543618486657800100969708597672403674917694191401536482752001 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP3 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (1566895543618486657800100969708597672403674917694191401536482752001) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1566895543618486657800100969708597672403674917694191401536482752001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (1566895543618486657800100969708597672403674917694191401536482752001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP3 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 3 q11EdgeS004G006082P06AtanP3 q11EdgeS004G006082P06AtanP4 q11EdgeS004G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0486f0f4b19ab158 : q11EdgeS004G006082P06AtanP5 = N3.frac (55437042960300631178430429242397921817513080106252001367570038038696699049962341249) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP5_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP5 = N3.frac (55437042960300631178430429242397921817513080106252001367570038038696699049962341249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_0486f0f4b19ab158
  have hBridge2 : q11EdgeS004G006082P06AtanP4 = N3.frac (1566895543618486657800100969708597672403674917694191401536482752001) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_b134703ad16e922c
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1566895543618486657800100969708597672403674917694191401536482752001 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (55437042960300631178430429242397921817513080106252001367570038038696699049962341249 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP4 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (55437042960300631178430429242397921817513080106252001367570038038696699049962341249) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55437042960300631178430429242397921817513080106252001367570038038696699049962341249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (55437042960300631178430429242397921817513080106252001367570038038696699049962341249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP4 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 4 q11EdgeS004G006082P06AtanP4 q11EdgeS004G006082P06AtanP5 q11EdgeS004G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9cb8f760a2f04956 : q11EdgeS004G006082P06AtanP6 = N3.frac (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanP6_exact : (q11EdgeS004G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P06AtanP6 = N3.frac (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9cb8f760a2f04956
  have hBridge2 : q11EdgeS004G006082P06AtanP5 = N3.frac (55437042960300631178430429242397921817513080106252001367570038038696699049962341249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_0486f0f4b19ab158
  have hBridge3 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (188096193 : Int) * (188096193 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (35380177821093249 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P06AtanDown ^ 2) = (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanDown) := pow_two q11EdgeS004G006082P06AtanDown
  have hBridge10 : (q11EdgeS004G006082P06AtanDown ^ 2) = N3.frac (35380177821093249) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55437042960300631178430429242397921817513080106252001367570038038696699049962341249 : Int) * (35380177821093249 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P06AtanP5 * (q11EdgeS004G006082P06AtanDown ^ 2)) = N3.frac (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P06AtanP5 * (q11EdgeS004G006082P06AtanDown ^ 2)) = q11EdgeS004G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P06AtanDown ^ 2) 5 q11EdgeS004G006082P06AtanP5 q11EdgeS004G006082P06AtanP6 q11EdgeS004G006082P06AtanP5_exact hBridge19
def q11EdgeS004G006082P06AtanSeries : QI := ⟨((622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263 : Rat) / (5005 * 2 ^ 442)), ((622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393 : Rat) / (5005 * 2 ^ 442))⟩
def q11EdgeS004G006082P06AtanShifted : QI := ⟨((2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903 : Rat) / (477313995361328125 * 2 ^ 442)), ((514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061 : Rat) / (95462799072265625 * 2 ^ 442))⟩
def q11EdgeS004G006082P06AtanPositive : QI := ⟨((1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Rat) / (95462799072265625 * 2 ^ 442)), ((5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Rat) / (477313995361328125 * 2 ^ 442))⟩
def q11EdgeS004G006082P06AtanValue : QI := ⟨((1205285213519 : Rat) / 1099511627776), ((1205285213521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f60ed6bb4f5a0b50 : q11EdgeS004G006082P06AtanSeries.lo = N3.frac (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5aebc7a8be76c181 : q11EdgeS004G006082P06AtanSeries.hi = N3.frac (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393) (((5005 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanSeries_exact : atser q11EdgeS004G006082P06AtanRatio = q11EdgeS004G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P06AtanRatio q11EdgeS004G006082P06AtanDown q11EdgeS004G006082P06AtanUp q11EdgeS004G006082P06AtanH0 q11EdgeS004G006082P06AtanP6 q11EdgeS004G006082P06AtanSeries
    q11EdgeS004G006082P06AtanDown_exact q11EdgeS004G006082P06AtanUp_exact q11EdgeS004G006082P06AtanH0_exact q11EdgeS004G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06AtanDown = N3.frac (188096193) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G006082P06AtanUp = N3.frac (12038156353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082P06AtanH0 = N3.frac (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917) (((385 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_d62b5ba299197ffb
  have hBridge7 : q11EdgeS004G006082P06AtanP6 = N3.frac (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9cb8f760a2f04956
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (188096193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188096193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (188096193 : Int) * (862267272736224479674817608923320179648279204723266544765631214134075610223635663441272834521327142765917 : Int) * (((385 * 2 ^ 374 : Nat) : Int) : Int) = (162189191350176517820239070207839354711917397409514055594679308620587413857217746912332699247780612861836477853981 : Int) * 17179869184 * ((385 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) = N3.frac (162189191350176517820239070207839354711917397409514055594679308620587413857217746912332699247780612861836477853981) (((385 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (188096193 : Int) * (1961372437811022023530410439830154245440892649964174659428591021356347829950459825232813176788128001 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) = N3.frac (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat)) = N3.frac (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((162189191350176517820239070207839354711917397409514055594679308620587413857217746912332699247780612861836477853981 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) - ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat))) = N3.frac (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((162189191350176517820239070207839354711917397409514055594679308620587413857217746912332699247780612861836477853981 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (368926688607382496065226623459507580170219513979942839825589526471110723197492871725737497234082844584800193 : Int) * ((385 * 2 ^ 374 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (622307400906591535288301324960826858125888467684075681739908176753844145448759587723372169913659988239968835884619330710975078709399873 : Int) * ((385 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) + ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat))) = N3.frac (622307400906591535288301324960826858125888467684075681739908176753844145448759587723372169913659988239968835884619330710975078709399873) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12038156353 : Int) * 17179869184 - (188096193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS004G006082P06AtanUp - q11EdgeS004G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((622307400906591535288301324960826858125888467684075681739908176753844145448759587723372169913659988239968835884619330710975078709399873 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 442 : Nat) : Int)) * (((5005 * 2 ^ 442 : Nat) : Int) : Int) = (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) + ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P06AtanUp - q11EdgeS004G006082P06AtanDown)) = N3.frac (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393) (((5005 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082P06AtanSeries.lo = N3.frac (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f60ed6bb4f5a0b50
  have hBridge52 : q11EdgeS004G006082P06AtanSeries.hi = N3.frac (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5aebc7a8be76c181
  have hInt53 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) - ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat))) = q11EdgeS004G006082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) = (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanH0) + ((q11EdgeS004G006082P06AtanDown * q11EdgeS004G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P06AtanUp - q11EdgeS004G006082P06AtanDown)) = q11EdgeS004G006082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cbda15c8b382176d : q11EdgeS004G006082P06AtanShifted.lo = N3.frac (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d16ca8107c75afa : q11EdgeS004G006082P06AtanShifted.hi = N3.frac (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanShifted_exact : atanS q11EdgeS004G006082P06AtanReduced = q11EdgeS004G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P06AtanReduced q11EdgeS004G006082P06AtanRatio q11EdgeS004G006082P06AtanIndex q11EdgeS004G006082P06AtanSeries q11EdgeS004G006082P06AtanShifted
    q11EdgeS004G006082P06AtanIndex_exact q11EdgeS004G006082P06AtanRatio_exact q11EdgeS004G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P06AtanSeries.lo = N3.frac (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f60ed6bb4f5a0b50
  have hBridge9 : q11EdgeS004G006082P06AtanSeries.hi = N3.frac (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393) (((5005 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_5aebc7a8be76c181
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (622307400906591535288301040887276630441366497459575617919071445684818380892772922019436787158403126170457607066746460467184748413251263 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G006082P06AtanSeries.lo) = N3.frac (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 442 : Nat) : Int) + (622307400958288177847601234925738359949388765408156391712349231480713945766703353116149330630145488212637195269966112213869483526787393 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G006082P06AtanSeries.hi) = N3.frac (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P06AtanShifted.lo = N3.frac (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cbda15c8b382176d
  have hBridge21 : q11EdgeS004G006082P06AtanShifted.hi = N3.frac (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9d16ca8107c75afa
  have hInt22 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G006082P06AtanSeries.lo) = q11EdgeS004G006082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G006082P06AtanSeries.hi) = q11EdgeS004G006082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f63ff17b3b1dc06e : q11EdgeS004G006082P06AtanPositive.lo = N3.frac (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6f56fdd2f0833dc : q11EdgeS004G006082P06AtanPositive.hi = N3.frac (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P06AtanPositive_exact : atanP q11EdgeS004G006082P06AtanMagnitude = q11EdgeS004G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P06AtanMagnitude q11EdgeS004G006082P06AtanReduced q11EdgeS004G006082P06AtanShifted q11EdgeS004G006082P06AtanPositive
    q11EdgeS004G006082P06AtanReduced_exact q11EdgeS004G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06AtanMagnitude = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (1 : Int) * 279879569225000000000 < (544765946137719166387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264886376912719166386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P06AtanShifted.lo = N3.frac (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cbda15c8b382176d
  have hBridge24 : q11EdgeS004G006082P06AtanShifted.hi = N3.frac (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_9d16ca8107c75afa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) - (514536452915920620300473335909988611195554535277526571663038066195973534385435471148661902654179970834785738784640872759034321222650081352092757192061 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) = (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P06AtanShifted.hi) = N3.frac (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) - (2572682264574672925471622007380315712597749449042898439599341179813820004895232952635713022859142820442964212310420031225603092082219163941992979061903 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) = (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P06AtanShifted.lo) = N3.frac (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P06AtanPositive.lo = N3.frac (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f63ff17b3b1dc06e
  have hBridge46 : q11EdgeS004G006082P06AtanPositive.hi = N3.frac (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d6f56fdd2f0833dc
  have hInt47 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) = (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P06AtanShifted.hi) = q11EdgeS004G006082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) = (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P06AtanShifted.lo) = q11EdgeS004G006082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P06AtanValue_exact : atanI q11EdgeS004G006082P06AtanArgument = q11EdgeS004G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P06AtanArgument q11EdgeS004G006082P06AtanMagnitude q11EdgeS004G006082P06AtanPositive q11EdgeS004G006082P06AtanValue
    q11EdgeS004G006082P06AtanMagnitude_exact q11EdgeS004G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06AtanArgument = N3.frac (544765946137719166387) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (0 : Int) * 279879569225000000000 ≤ (544765946137719166387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544765946137719166387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P06AtanPositive.lo = N3.frac (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531) (((95462799072265625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f63ff17b3b1dc06e
  have hBridge10 : q11EdgeS004G006082P06AtanPositive.hi = N3.frac (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817) (((477313995361328125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d6f56fdd2f0833dc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1205285213519 : Int) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) ≤ (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 817502369391233832016659695421904352738657436115183322382903910918345039157238888758911748130391747238222738956738542996817902784631608183732679213056 rfl
  have hInt13 : (1188453652674487994229895000519027728525606905277953334372312708654522727748319714967724750368446757953379999539897801536228682623483809982974191014531 : Int) * 1099511627776 < ((1205285213519 : Int)+1) * ((95462799072265625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266654803973975415810681163299668610987855654686063705642740643845418995652695192750078244256422204978764996266841525519120820645768391816267320786943 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P06AtanPositive.lo) = N3.frac (1205285213519) 1099511627776 := root129_rdn_cert (1205285213519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1205285213521 : Int)-1) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) < (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4087511882717501500908246385726696877822335144098416564321555920352314669900078306231265142848210830291689654876003714498708374826039872907580635348991 rfl
  have hInt17 : (5942268263377370147207323604098896217203741275202540414670575521708692481474184091815314343124239175535589229121943689056136620529039794446240230056817 : Int) * 1099511627776 ≤ (1205285213521 : Int) * ((477313995361328125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1333273984108544738228457907881167940810230309907818575806666853466505504149592101313684819085858930793249021241896628080985242325960127092419364651008 rfl
  have hBridge18 : (rup q11EdgeS004G006082P06AtanPositive.hi) = N3.frac (1205285213521) 1099511627776 := root129_rup_cert (1205285213521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P06AtanValue.lo = N3.frac (1205285213519) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082P06AtanValue.hi = N3.frac (1205285213521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205285213519 : Int) * 1099511627776 = (1205285213519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P06AtanPositive.lo) = q11EdgeS004G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205285213521 : Int) * 1099511627776 = (1205285213521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P06AtanPositive.hi) = q11EdgeS004G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P06 : EV := ⟨⟨((-177583091245 : Rat) / 1099511627776), ((-88791545621 : Rat) / 549755813888)⟩, ⟨((166385742123 : Rat) / 549755813888), ((332771484247 : Rat) / 1099511627776)⟩, ⟨((1205285213519 : Rat) / 1099511627776), ((1205285213521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082P06AtU_exact : edge q11EdgeS004G006082P06U q11EdgeS004G006082Y = q11EdgeS004G006082P06 := by
  refine q11Edge082_exact q11EdgeS004G006082P06U q11EdgeS004G006082Y q11EdgeS004G006082P06LogArgument q11EdgeS004G006082P06AtanArgument q11EdgeS004G006082P06LogValue q11EdgeS004G006082P06AtanValue q11EdgeS004G006082P06
    q11EdgeS004G006082P06LogArgument_exact q11EdgeS004G006082P06AtanArgument_exact q11EdgeS004G006082P06LogValue_exact q11EdgeS004G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P06U = N3.frac (1634297838413157499161) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (1634297838413157499161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634297838413157499161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P06LogValue.lo = N3.frac (166385742123) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G006082P06LogValue.hi = N3.frac (332771484247) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (166385742123 : Int) * (549755813888 : Int) = (166385742123 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) = N3.frac (166385742123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (332771484247 : Int) * (1099511627776 : Int) = (332771484247 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) = N3.frac (332771484247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P06AtanValue.lo = N3.frac (1205285213519) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082P06AtanValue.hi = N3.frac (1205285213521) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((166385742123 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-383370071765 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-383370071765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1634297838413157499161 : Int) * (-383370071765 : Int) * (149264024333220568360426668032000 : Int) = (-125308175919567312834720099457833 : Int) * 1357548392963695445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-125308175919567312834720099457833) (149264024333220568360426668032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1205285213519 : Int) * (4664500760413142761263333376 : Int) = (3162512872058998747057265625 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.lo) = N3.frac (3162512872058998747057265625) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (149264024333220568360426668032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-125308175919567312834720099457833 : Int) * 4664500760413142761263333376 + (3162512872058998747057265625 : Int) * 149264024333220568360426668032000) * (149264024333220568360426668032000 : Int) = (-24107764013679352928887599457833 : Int) * 149264024333220568360426668032000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.lo)) = N3.frac (-24107764013679352928887599457833) (149264024333220568360426668032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((332771484247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-766740143529 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-766740143529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1634297838413157499161 : Int) * (-766740143529 : Int) * (1492640243332205683604266680320000 : Int) = (-1253081759194038830508787837079169 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1253081759194038830508787837079169) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1205285213521 : Int) * (4664500760413142761263333376 : Int) = (3162512872064246488980234375 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.hi) = N3.frac (3162512872064246488980234375) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1253081759194038830508787837079169 : Int) * 4664500760413142761263333376 + (3162512872064246488980234375 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (-241077640133479954035112837079169 : Int) * 1492640243332205683604266680320000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.hi)) = N3.frac (-241077640133479954035112837079169) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (149264024333220568360426668032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-177583091245 : Int) * 149264024333220568360426668032000 ≤ (-24107764013679352928887599457833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41948006096811383434923676270592 rfl
  have hInt80 : (-24107764013679352928887599457833 : Int) * 1099511627776 < ((-177583091245 : Int)+1) * 149264024333220568360426668032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107316018236409184925502991761407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.lo))) = N3.frac (-177583091245) 1099511627776 := root129_rdn_cert (-177583091245 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-177583091242 : Int)-1) * 1492640243332205683604266680320000 < (-241077640133479954035112837079169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077514095327104038620675866361855 rfl
  have hInt84 : (-241077640133479954035112837079169 : Int) * 1099511627776 ≤ (-177583091242 : Int) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415126148005101644983590813958144 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.hi))) = N3.frac (-177583091242) 1099511627776 := root129_rup_cert (-177583091242 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P06.g.lo = N3.frac (-177583091245) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-177583091245 : Int) * 1099511627776 = (-177583091245 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.lo))) = q11EdgeS004G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P06.g.hi = N3.frac (-88791545621) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-177583091242 : Int) * 549755813888 = (-88791545621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P06AtanValue.hi))) = q11EdgeS004G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P06.l.lo = N3.frac (166385742123) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (166385742123 : Int) * 549755813888 = (166385742123 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.lo) = q11EdgeS004G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P06.l.hi = N3.frac (332771484247) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (332771484247 : Int) * 1099511627776 = (332771484247 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P06LogValue.hi) = q11EdgeS004G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P06.a.lo = N3.frac (1205285213519) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1205285213519 : Int) * 1099511627776 = (1205285213519 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082P06AtanValue.lo = q11EdgeS004G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P06.a.hi = N3.frac (1205285213521) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1205285213521 : Int) * 1099511627776 = (1205285213521 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082P06AtanValue.hi = q11EdgeS004G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P06_exact : edge (q11EdgeS004G006082X - pinnedEdge 6) q11EdgeS004G006082Y = q11EdgeS004G006082P06 := by
  rw [q11EdgeS004G006082P06U_exact]
  exact q11EdgeS004G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
