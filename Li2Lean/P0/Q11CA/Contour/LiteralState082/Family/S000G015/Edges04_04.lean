/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P04U : Rat := ((8281363800732348589579 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082P04LogArgument : Rat := ((68599517240890454355880010137058350587397241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082P04AtanArgument : Rat := ((8281363800732348589579 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082P04U_exact : q11EdgeS000G015082X - pinnedEdge 4 = q11EdgeS000G015082P04U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (24 : Int) * 5000706731023829605000) * (5000706731023829605000 : Int) = (8281363800732348589579 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 4) = N3.frac (8281363800732348589579) (5000706731023829605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P04U = N3.frac (8281363800732348589579) (5000706731023829605000) := rfl
  have hInt9 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8281363800732348589579 : Int) * 5000706731023829605000 = (8281363800732348589579 : Int) * 5000706731023829605000 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 4) = q11EdgeS000G015082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P04LogArgument_exact : q11EdgeS000G015082P04U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P04LogArgument := by
  have hBridge1 : q11EdgeS000G015082P04U = N3.frac (8281363800732348589579) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8281363800732348589579 : Int) * (8281363800732348589579 : Int) * (25007067809707036093241710360074456025000000 : Int) = (68580986400080130197977510137058350587397241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082P04U * q11EdgeS000G015082P04U) = N3.frac (68580986400080130197977510137058350587397241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04U ^ 2) = (q11EdgeS000G015082P04U * q11EdgeS000G015082P04U) := pow_two q11EdgeS000G015082P04U
  have hBridge8 : (q11EdgeS000G015082P04U ^ 2) = N3.frac (68580986400080130197977510137058350587397241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68580986400080130197977510137058350587397241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P04U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P04LogArgument = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 = (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082P04U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P04AtanArgument_exact : q11EdgeS000G015082P04U / q11EdgeS000G015082Y = q11EdgeS000G015082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P04U = N3.frac (8281363800732348589579) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8281363800732348589579 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (8281363800732348589579 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P04U / q11EdgeS000G015082Y) = N3.frac (8281363800732348589579) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P04AtanArgument = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8281363800732348589579 : Int) * 136128030950000000000 = (8281363800732348589579 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P04U / q11EdgeS000G015082Y) = q11EdgeS000G015082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P04LogK : Int := 2
def q11EdgeS000G015082P04LogDown : Rat := ((754046490377 : Rat) / 1099511627776)
def q11EdgeS000G015082P04LogUp : Rat := ((377023245189 : Rat) / 549755813888)
def q11EdgeS000G015082P04LogY : Rat := ((-345465137399 : Rat) / 1853558118153)
theorem q11EdgeS000G015082P04LogK_exact : logRed q11EdgeS000G015082P04LogArgument = q11EdgeS000G015082P04LogK := by
  have hBridge1 : q11EdgeS000G015082P04LogArgument = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1395823175439539177833341915449697369843639 : Int) * 68599517240890454355880010137058350587397241 + (3829029325526545873925891732692514845946566 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P04LogArgument.num = (68599517240890454355880010137058350587397241 : Int) ∧ q11EdgeS000G015082P04LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (-1395823175439539177833341915449697369843639) (3829029325526545873925891732692514845946566) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68599517240890454355880010137058350587397241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68599517240890454355880010137058350587397241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68599517240890454355880010137058350587397241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50014135619414072186483420720148912050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68599517240890454355880010137058350587397241 : Int) * 1 * (50014135619414072186483420720148912050000000 : Int) = (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P04LogArgument / pow2z (1 : Int)) = N3.frac (68599517240890454355880010137058350587397241) (50014135619414072186483420720148912050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50014135619414072186483420720148912050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50014135619414072186483420720148912049999999 rfl
  have hInt41 : (4 : Int) * 50014135619414072186483420720148912050000000 < (68599517240890454355880010137058350587397241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5742009245015074321706347530579403562191722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68599517240890454355880010137058350587397241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G015082P04LogDown_exact : rdn (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK) = q11EdgeS000G015082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogArgument = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68599517240890454355880010137058350587397241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK) = N3.frac (68599517240890454355880010137058350587397241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754046490377 : Int) * 100028271238828144372966841440297824100000000 ≤ (68599517240890454355880010137058350587397241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62267541846751439684789874408137517341366016 rfl
  have hInt18 : (68599517240890454355880010137058350587397241 : Int) * 1099511627776 < ((754046490377 : Int)+1) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37760729392076704688176967032160306758633983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK)) = N3.frac (754046490377) 1099511627776 := root129_rdn_cert (754046490377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P04LogDown = N3.frac (754046490377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754046490377 : Int) * 1099511627776 = (754046490377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK)) = q11EdgeS000G015082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P04LogUp_exact : rup (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK) = q11EdgeS000G015082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G015082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogArgument = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68599517240890454355880010137058350587397241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (68599517240890454355880010137058350587397241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK) = N3.frac (68599517240890454355880010137058350587397241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100028271238828144372966841440297824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754046490378 : Int)-1) * 100028271238828144372966841440297824100000000 < (68599517240890454355880010137058350587397241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62267541846751439684789874408137517341366015 rfl
  have hInt18 : (68599517240890454355880010137058350587397241 : Int) * 1099511627776 ≤ (754046490378 : Int) * 100028271238828144372966841440297824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37760729392076704688176967032160306758633984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK)) = N3.frac (754046490378) 1099511627776 := root129_rup_cert (754046490378 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P04LogUp = N3.frac (377023245189) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754046490378 : Int) * 549755813888 = (377023245189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P04LogArgument / pow2z q11EdgeS000G015082P04LogK)) = q11EdgeS000G015082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P04LogY_exact : logCoordinate q11EdgeS000G015082P04LogDown = q11EdgeS000G015082P04LogY := by
  have hBridge1 : q11EdgeS000G015082P04LogDown = N3.frac (754046490377) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754046490377 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345465137399 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P04LogDown - (1 : Rat)) = N3.frac (-345465137399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754046490377 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853558118153 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P04LogDown + (1 : Rat)) = N3.frac (1853558118153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345465137399 : Int) * 1099511627776 * (1853558118153 : Int) = (-345465137399 : Int) * 1099511627776 * (1853558118153 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P04LogDown - (1 : Rat)) / (q11EdgeS000G015082P04LogDown + (1 : Rat))) = N3.frac (-345465137399) (1853558118153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P04LogDown = ((q11EdgeS000G015082P04LogDown - (1 : Rat)) / (q11EdgeS000G015082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P04LogDown = N3.frac (-345465137399) (1853558118153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt23 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345465137399 : Int) * 1853558118153 = (-345465137399 : Int) * 1853558118153 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P04LogDown = q11EdgeS000G015082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P04LogH0 : Rat := ((26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924 : Rat) / 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695)
def q11EdgeS000G015082P04LogH1 : Rat := ((2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429 : Rat) / 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855)
def q11EdgeS000G015082P04LogH2 : Rat := ((457473933776104947507907458973484623653096125974754386837508937054078621344 : Rat) / 2230488233567557922855953056791515935045804077461349060581349170911046801095)
def q11EdgeS000G015082P04LogH3 : Rat := ((19064353561438885561141837728844012265325538282225 : Rat) / 129842693642329202447448764913832004199236535578091)
def q11EdgeS000G015082P04LogH4 : Rat := ((4318507791278087480645812 : Rat) / 37792454671079797789445499)
def q11EdgeS000G015082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P04LogP1 : Rat := ((119346161158109948485201 : Rat) / 3435677697370890708131409)
def q11EdgeS000G015082P04LogP2 : Rat := ((14243506183177551760231765136714913994516010401 : Rat) / 11803881240211745677040796810348364018112412325281)
def q11EdgeS000G015082P04LogP3 : Rat := ((1699907784394043612833298266482049282021081512992032235722731910575601 : Rat) / 40554331519410144051926419214391198819014619590206346556024530380200850929)
def q11EdgeS000G015082P04LogP4 : Rat := ((202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801 : Rat) / 139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961)
def q11EdgeS000G015082P04LogP5 : Rat := ((24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001 : Rat) / 478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049)
def q11EdgeS000G015082P04LogP6 : Rat := ((2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201 : Rat) / 1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041)
theorem q11EdgeS000G015082P04LogH6_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 6 0 = q11EdgeS000G015082P04LogH6 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P04LogH5_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 5 1 = q11EdgeS000G015082P04LogH5 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435677697370890708131409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH6)) = q11EdgeS000G015082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 5 0 q11EdgeS000G015082P04LogH6 q11EdgeS000G015082P04LogH5 q11EdgeS000G015082P04LogH6_exact hBridge32
theorem q11EdgeS000G015082P04LogH4_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 4 2 = q11EdgeS000G015082P04LogH4 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH4 = N3.frac (4318507791278087480645812) (37792454671079797789445499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (1 : Int) * (37792454671079797789445499 : Int) = (119346161158109948485201 : Int) * 3435677697370890708131409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH5) = N3.frac (119346161158109948485201) (37792454671079797789445499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37792454671079797789445499 + (119346161158109948485201 : Int) * 9) * (37792454671079797789445499 : Int) = (4318507791278087480645812 : Int) * 9 * 37792454671079797789445499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH5)) = N3.frac (4318507791278087480645812) (37792454671079797789445499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4318507791278087480645812 : Int) * 37792454671079797789445499 = (4318507791278087480645812 : Int) * 37792454671079797789445499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH5)) = q11EdgeS000G015082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 4 1 q11EdgeS000G015082P04LogH5 q11EdgeS000G015082P04LogH4 q11EdgeS000G015082P04LogH5_exact hBridge32
theorem q11EdgeS000G015082P04LogH3_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 3 3 = q11EdgeS000G015082P04LogH3 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH3 = N3.frac (19064353561438885561141837728844012265325538282225) (129842693642329202447448764913832004199236535578091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH4 = N3.frac (4318507791278087480645812) (37792454671079797789445499) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37792454671079797789445499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (4318507791278087480645812 : Int) * (129842693642329202447448764913832004199236535578091 : Int) = (515397326820428068649157026868011665434604628212 : Int) * 3435677697370890708131409 * 37792454671079797789445499 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH4) = N3.frac (515397326820428068649157026868011665434604628212) (129842693642329202447448764913832004199236535578091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129842693642329202447448764913832004199236535578091 + (515397326820428068649157026868011665434604628212 : Int) * 7) * (129842693642329202447448764913832004199236535578091 : Int) = (19064353561438885561141837728844012265325538282225 : Int) * 7 * 129842693642329202447448764913832004199236535578091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH4)) = N3.frac (19064353561438885561141837728844012265325538282225) (129842693642329202447448764913832004199236535578091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19064353561438885561141837728844012265325538282225 : Int) * 129842693642329202447448764913832004199236535578091 = (19064353561438885561141837728844012265325538282225 : Int) * 129842693642329202447448764913832004199236535578091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH4)) = q11EdgeS000G015082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 3 2 q11EdgeS000G015082P04LogH4 q11EdgeS000G015082P04LogH3 q11EdgeS000G015082P04LogH4_exact hBridge32
theorem q11EdgeS000G015082P04LogH2_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 2 4 = q11EdgeS000G015082P04LogH2 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH2 = N3.frac (457473933776104947507907458973484623653096125974754386837508937054078621344) (2230488233567557922855953056791515935045804077461349060581349170911046801095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH3 = N3.frac (19064353561438885561141837728844012265325538282225) (129842693642329202447448764913832004199236535578091) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129842693642329202447448764913832004199236535578091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446097646713511584571190611358303187009160815492269812116269834182209360219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (19064353561438885561141837728844012265325538282225 : Int) * (446097646713511584571190611358303187009160815492269812116269834182209360219 : Int) = (2275257412518672587343369523036287328787062096496914944247820574373852225 : Int) * 3435677697370890708131409 * 129842693642329202447448764913832004199236535578091 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH3) = N3.frac (2275257412518672587343369523036287328787062096496914944247820574373852225) (446097646713511584571190611358303187009160815492269812116269834182209360219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (446097646713511584571190611358303187009160815492269812116269834182209360219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2230488233567557922855953056791515935045804077461349060581349170911046801095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 446097646713511584571190611358303187009160815492269812116269834182209360219 + (2275257412518672587343369523036287328787062096496914944247820574373852225 : Int) * 5) * (2230488233567557922855953056791515935045804077461349060581349170911046801095 : Int) = (457473933776104947507907458973484623653096125974754386837508937054078621344 : Int) * 5 * 446097646713511584571190611358303187009160815492269812116269834182209360219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH3)) = N3.frac (457473933776104947507907458973484623653096125974754386837508937054078621344) (2230488233567557922855953056791515935045804077461349060581349170911046801095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2230488233567557922855953056791515935045804077461349060581349170911046801095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2230488233567557922855953056791515935045804077461349060581349170911046801095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (457473933776104947507907458973484623653096125974754386837508937054078621344 : Int) * 2230488233567557922855953056791515935045804077461349060581349170911046801095 = (457473933776104947507907458973484623653096125974754386837508937054078621344 : Int) * 2230488233567557922855953056791515935045804077461349060581349170911046801095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH3)) = q11EdgeS000G015082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 2 3 q11EdgeS000G015082P04LogH3 q11EdgeS000G015082P04LogH2 q11EdgeS000G015082P04LogH3_exact hBridge32
theorem q11EdgeS000G015082P04LogH1_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 1 5 = q11EdgeS000G015082P04LogH1 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH1 = N3.frac (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429) (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH2 = N3.frac (457473933776104947507907458973484623653096125974754386837508937054078621344) (2230488233567557922855953056791515935045804077461349060581349170911046801095) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2230488233567557922855953056791515935045804077461349060581349170911046801095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (457473933776104947507907458973484623653096125974754386837508937054078621344 : Int) * (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) = (54597757826077539120837479406868265188420812625043630384941381275322158584680878160187531266730144 : Int) * 3435677697370890708131409 * 2230488233567557922855953056791515935045804077461349060581349170911046801095 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH2) = N3.frac (54597757826077539120837479406868265188420812625043630384941381275322158584680878160187531266730144) (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 + (54597757826077539120837479406868265188420812625043630384941381275322158584680878160187531266730144 : Int) * 3) * (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) = (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429 : Int) * 3 * 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH2)) = N3.frac (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429) (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429 : Int) * 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 = (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429 : Int) * 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH2)) = q11EdgeS000G015082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 1 4 q11EdgeS000G015082P04LogH2 q11EdgeS000G015082P04LogH1 q11EdgeS000G015082P04LogH2_exact hBridge32
theorem q11EdgeS000G015082P04LogH0_exact : hsum (q11EdgeS000G015082P04LogY ^ 2) 0 6 = q11EdgeS000G015082P04LogH0 := by
  have hBridge1 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt2 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge6 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge8 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P04LogH0 = N3.frac (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924) (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P04LogH1 = N3.frac (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429) (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855) := rfl
  have hInt19 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119346161158109948485201 : Int) * (2609010650598161825367001350414041167584993223007694947451142669407920348498558326325024022715094429 : Int) * (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) = (311375405569513507077720139038971954107014832075951018060895961195046932785994401710118151405888894675099448829666224045229 : Int) * 3435677697370890708131409 * 7663238678316252858738491613021518707189717231147953951198603864397794569741632344494509474345092855 := rfl
  have hBridge23 : ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH1) = N3.frac (311375405569513507077720139038971954107014832075951018060895961195046932785994401710118151405888894675099448829666224045229) (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 + (311375405569513507077720139038971954107014832075951018060895961195046932785994401710118151405888894675099448829666224045229 : Int) * 1) * (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) = (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924 : Int) * 1 * 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH1)) = N3.frac (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924) (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924 : Int) * 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 = (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924 : Int) * 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P04LogY ^ 2) * q11EdgeS000G015082P04LogH1)) = q11EdgeS000G015082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 0 5 q11EdgeS000G015082P04LogH1 q11EdgeS000G015082P04LogH0 q11EdgeS000G015082P04LogH1_exact hBridge32
theorem q11EdgeS000G015082P04LogP0_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P04LogP0 := by
  have hBridge1 : q11EdgeS000G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P04LogP1_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P04LogP1 := by
  have hBridge1 : q11EdgeS000G015082P04LogP1 = N3.frac (119346161158109948485201) (3435677697370890708131409) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119346161158109948485201 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP0 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119346161158109948485201 : Int) * 3435677697370890708131409 = (119346161158109948485201 : Int) * 3435677697370890708131409 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP0 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 0 q11EdgeS000G015082P04LogP0 q11EdgeS000G015082P04LogP1 q11EdgeS000G015082P04LogP0_exact hBridge19
theorem q11EdgeS000G015082P04LogP2_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P04LogP2 := by
  have hBridge1 : q11EdgeS000G015082P04LogP2 = N3.frac (14243506183177551760231765136714913994516010401) (11803881240211745677040796810348364018112412325281) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP1 = N3.frac (119346161158109948485201) (3435677697370890708131409) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11803881240211745677040796810348364018112412325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119346161158109948485201 : Int) * (119346161158109948485201 : Int) * (11803881240211745677040796810348364018112412325281 : Int) = (14243506183177551760231765136714913994516010401 : Int) * 3435677697370890708131409 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP1 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (14243506183177551760231765136714913994516010401) (11803881240211745677040796810348364018112412325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11803881240211745677040796810348364018112412325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11803881240211745677040796810348364018112412325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14243506183177551760231765136714913994516010401 : Int) * 11803881240211745677040796810348364018112412325281 = (14243506183177551760231765136714913994516010401 : Int) * 11803881240211745677040796810348364018112412325281 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP1 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 1 q11EdgeS000G015082P04LogP1 q11EdgeS000G015082P04LogP2 q11EdgeS000G015082P04LogP1_exact hBridge19
theorem q11EdgeS000G015082P04LogP3_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P04LogP3 := by
  have hBridge1 : q11EdgeS000G015082P04LogP3 = N3.frac (1699907784394043612833298266482049282021081512992032235722731910575601) (40554331519410144051926419214391198819014619590206346556024530380200850929) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP2 = N3.frac (14243506183177551760231765136714913994516010401) (11803881240211745677040796810348364018112412325281) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (11803881240211745677040796810348364018112412325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40554331519410144051926419214391198819014619590206346556024530380200850929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14243506183177551760231765136714913994516010401 : Int) * (119346161158109948485201 : Int) * (40554331519410144051926419214391198819014619590206346556024530380200850929 : Int) = (1699907784394043612833298266482049282021081512992032235722731910575601 : Int) * 11803881240211745677040796810348364018112412325281 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP2 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (1699907784394043612833298266482049282021081512992032235722731910575601) (40554331519410144051926419214391198819014619590206346556024530380200850929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40554331519410144051926419214391198819014619590206346556024530380200850929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40554331519410144051926419214391198819014619590206346556024530380200850929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1699907784394043612833298266482049282021081512992032235722731910575601 : Int) * 40554331519410144051926419214391198819014619590206346556024530380200850929 = (1699907784394043612833298266482049282021081512992032235722731910575601 : Int) * 40554331519410144051926419214391198819014619590206346556024530380200850929 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP2 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 2 q11EdgeS000G015082P04LogP2 q11EdgeS000G015082P04LogP3 q11EdgeS000G015082P04LogP2_exact hBridge19
theorem q11EdgeS000G015082P04LogP4_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P04LogP4 := by
  have hBridge1 : q11EdgeS000G015082P04LogP4 = N3.frac (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801) (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP3 = N3.frac (1699907784394043612833298266482049282021081512992032235722731910575601) (40554331519410144051926419214391198819014619590206346556024530380200850929) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (40554331519410144051926419214391198819014619590206346556024530380200850929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1699907784394043612833298266482049282021081512992032235722731910575601 : Int) * (119346161158109948485201 : Int) * (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 : Int) = (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801 : Int) * 40554331519410144051926419214391198819014619590206346556024530380200850929 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP3 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801) (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801 : Int) * 139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 = (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801 : Int) * 139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP3 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 3 q11EdgeS000G015082P04LogP3 q11EdgeS000G015082P04LogP4 q11EdgeS000G015082P04LogP3_exact hBridge19
theorem q11EdgeS000G015082P04LogP5_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P04LogP5 := by
  have hBridge1 : q11EdgeS000G015082P04LogP5 = N3.frac (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001) (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP4 = N3.frac (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801) (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202877468390217148678358885103166833794318506752817997530597426349085197221715169921940180801 : Int) * (119346161158109948485201 : Int) * (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 : Int) = (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001 : Int) * 139331612333022779249790756600391249221631222384508253658156433898141719449847860808991081351728961 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP4 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001) (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001 : Int) * 478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 = (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001 : Int) * 478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP4 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 4 q11EdgeS000G015082P04LogP4 q11EdgeS000G015082P04LogP5 q11EdgeS000G015082P04LogP4_exact hBridge19
theorem q11EdgeS000G015082P04LogP6_exact : (q11EdgeS000G015082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P04LogP6 := by
  have hBridge1 : q11EdgeS000G015082P04LogP6 = N3.frac (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201) (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041) := rfl
  have hBridge2 : q11EdgeS000G015082P04LogP5 = N3.frac (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001) (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049) := rfl
  have hBridge3 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hInt4 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge8 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge10 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge9.trans hBridge8
  have hInt11 : (478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24212647037848212727113584343948393360765069529687396658947119109244496859170663607943847014587803167852006012826001 : Int) * (119346161158109948485201 : Int) * (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 : Int) = (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201 : Int) * 478698513031293299624746272589872549390537537740218232059807773814343350107275066457823384070965016165959877378743739036049 * 3435677697370890708131409 := rfl
  have hBridge15 : (q11EdgeS000G015082P04LogP5 * (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201) (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201 : Int) * 1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 = (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201 : Int) * 1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 := rfl
  have hBridge19 : (q11EdgeS000G015082P04LogP5 * (q11EdgeS000G015082P04LogY ^ 2)) = q11EdgeS000G015082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04LogY ^ 2) 5 q11EdgeS000G015082P04LogP5 q11EdgeS000G015082P04LogP6 q11EdgeS000G015082P04LogP5_exact hBridge19
def q11EdgeS000G015082P04LogPositive : QI := ⟨((17336669841 : Rat) / 17179869184), ((554773435659 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P04LogPositive_exact : logPos q11EdgeS000G015082P04LogArgument q11EdgeS000G015082P04LogK = q11EdgeS000G015082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P04LogArgument q11EdgeS000G015082P04LogK q11EdgeS000G015082P04LogDown q11EdgeS000G015082P04LogUp q11EdgeS000G015082P04LogY q11EdgeS000G015082P04LogH0 q11EdgeS000G015082P04LogP6 q11EdgeS000G015082P04LogPositive
    q11EdgeS000G015082P04LogDown_exact q11EdgeS000G015082P04LogUp_exact q11EdgeS000G015082P04LogY_exact q11EdgeS000G015082P04LogH0_exact q11EdgeS000G015082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04LogDown = N3.frac (754046490377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P04LogUp = N3.frac (377023245189) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082P04LogY = N3.frac (-345465137399) (1853558118153) := rfl
  have hBridge7 : q11EdgeS000G015082P04LogH0 = N3.frac (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924) (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695) := rfl
  have hBridge8 : q11EdgeS000G015082P04LogP6 = N3.frac (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201) (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754046490377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754046490376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853558118153 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853558118152 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345465137399 : Int) * 1 < (0 : Int) * 1853558118153 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345465137398 rfl
  have hBridge16 : q11EdgeS000G015082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P04LogY) = N3.frac (345465137399) (1853558118153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345465137399) (1853558118153))
  have hInt18 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345465137399 : Int) * (26639793622290644986438765131481962170586579407787953781350323520983931188686123056890404275308964783802892704660571871027924 : Int) * (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) = (-9203119964005641579352398487847306361751812931536889503731251118929815247770612896133265406654268542212918657949219189082576272025729676 : Int) * 1853558118153 * 26328418216721131479361044992442990216479564575712002763289427559788884255900128655180286123903075889127793255830905646982695 := rfl
  have hBridge22 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0) = N3.frac (-9203119964005641579352398487847306361751812931536889503731251118929815247770612896133265406654268542212918657949219189082576272025729676) (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9203119964005641579352398487847306361751812931536889503731251118929815247770612896133265406654268542212918657949219189082576272025729676 : Int) * (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) = (-18406239928011283158704796975694612723503625863073779007462502237859630495541225792266530813308537084425837315898438378165152544051459352 : Int) * 1 * 48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) = N3.frac (-18406239928011283158704796975694612723503625863073779007462502237859630495541225792266530813308537084425837315898438378165152544051459352) (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3048461411783434705938694473209763053702477423952404360042782671620606683224353648685955897657417292365656422549103000837844078108240648332895293087968181783273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345465137399 : Int) * (2889686475443466265536882403987802003848731897488481111921396210573427593948831202044683311506324497141170849408032607560728520587136511201 : Int) * (3048461411783434705938694473209763053702477423952404360042782671620606683224353648685955897657417292365656422549103000837844078108240648332895293087968181783273 : Int) = (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 1853558118153 * 1644653804986223083065908128973315046585207867663347557516559346061234807894480448698884762461215647573825051473410432314489899347263787135680163041 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) = N3.frac (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199) (3048461411783434705938694473209763053702477423952404360042782671620606683224353648685955897657417292365656422549103000837844078108240648332895293087968181783273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853558118153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345465137399 : Int) * (-345465137399 : Int) * (3435677697370890708131409 : Int) = (119346161158109948485201 : Int) * 1853558118153 * 1853558118153 := rfl
  have hBridge37 : (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) = N3.frac (119346161158109948485201) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P04LogY ^ 2) = (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogY) := pow_two q11EdgeS000G015082P04LogY
  have hBridge39 : (q11EdgeS000G015082P04LogY ^ 2) = N3.frac (119346161158109948485201) (3435677697370890708131409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435677697370890708131409 - (119346161158109948485201 : Int) * 1) * (3435677697370890708131409 : Int) = (3316331536212780759646208 : Int) * 1 * 3435677697370890708131409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2)) = N3.frac (3316331536212780759646208) (3435677697370890708131409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3048461411783434705938694473209763053702477423952404360042782671620606683224353648685955897657417292365656422549103000837844078108240648332895293087968181783273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435677697370890708131409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2942566098258130651638471949474041260115142435698779746347688546490658343672939275257258030681465599588129433417141292472937923913191324252911958042599411941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316331536212780759646208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 3435677697370890708131409 * (2942566098258130651638471949474041260115142435698779746347688546490658343672939275257258030681465599588129433417141292472937923913191324252911958042599411941376 : Int) = (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 3048461411783434705938694473209763053702477423952404360042782671620606683224353648685955897657417292365656422549103000837844078108240648332895293087968181783273 * (3316331536212780759646208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))) = N3.frac (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199) (2942566098258130651638471949474041260115142435698779746347688546490658343672939275257258030681465599588129433417141292472937923913191324252911958042599411941376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2942566098258130651638471949474041260115142435698779746347688546490658343672939275257258030681465599588129433417141292472937923913191324252911958042599411941376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * (1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 : Int) = (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 1 * 2942566098258130651638471949474041260115142435698779746347688546490658343672939275257258030681465599588129433417141292472937923913191324252911958042599411941376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2)))) = N3.frac (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199) (1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G015082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G015082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((377023245189 : Int) * 1099511627776 - (754046490377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754046490377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754046490377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754046490377 : Int) = (1 : Int) * 1099511627776 * (754046490377 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) / q11EdgeS000G015082P04LogDown) = N3.frac (1) (754046490377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18406239928011283158704796975694612723503625863073779007462502237859630495541225792266530813308537084425837315898438378165152544051459352 : Int) * 1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 - (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335) * (80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840 : Int) = (-30520597023087067348926509612152081953322047738700840130962153739643671246919677438411945018751558359397882508294401981577290323858808907570082336252570019309553 : Int) * 48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 * 1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) = N3.frac (-30520597023087067348926509612152081953322047738700840130962153739643671246919677438411945018751558359397882508294401981577290323858808907570082336252570019309553) (80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-30520597023087067348926509612152081953322047738700840130962153739643671246919677438411945018751558359397882508294401981577290323858808907570082336252570019309553 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840) * (7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000 : Int) = (7787621467681174928702123984752576718318515736934068548630678077330795944968302562741894118219643190322642344895688799152613856009285149434438268129318957694431610187500152031 : Int) * 80920567702098592920057978610536134653166416981716443024561435028493104451005830069574595843740303988673559418971385543005792907612761416955078846171483828387840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogK : Rat) * L2.lo)) = N3.frac (7787621467681174928702123984752576718318515736934068548630678077330795944968302562741894118219643190322642344895688799152613856009285149434438268129318957694431610187500152031) (7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18406239928011283158704796975694612723503625863073779007462502237859630495541225792266530813308537084425837315898438378165152544051459352 : Int) * 1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 + (998285935279109112880520498195751444779609691777772110349741438773667100321910952189824849946974710062354170190479522585239324601173114994022967506199 : Int) * 48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335) * (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) = (-10173532304425204822741502398431609050596462937647924678469073867057370993938765467667246759290274955076888133811814420208180946494161067147013228970014531209221 : Int) * 48801253323730784582873347515048193051794051803537581732017487259802899195333772157206561782765883936420059739807578365398945086756362335 * 1471283049129065325819235974737020630057571217849389873173844273245329171836469637628629015340732799794064716708570646236468961956595662126455979021299705970688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) = N3.frac (-10173532304425204822741502398431609050596462937647924678469073867057370993938765467667246759290274955076888133811814420208180946494161067147013228970014531209221) (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754046490377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10173532304425204822741502398431609050596462937647924678469073867057370993938765467667246759290274955076888133811814420208180946494161067147013228970014531209221 : Int) * 754046490377 + (1 : Int) * 26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280) * (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) = (-10173532304389433125755179621600997930931451762049614297818659150360463534716416649329123108351477292600329980778179279958437617485120750195031411976094327064581 : Int) * 26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 * 754046490377 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) / q11EdgeS000G015082P04LogDown)) = N3.frac (-10173532304389433125755179621600997930931451762049614297818659150360463534716416649329123108351477292600329980778179279958437617485120750195031411976094327064581) (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10173532304389433125755179621600997930931451762049614297818659150360463534716416649329123108351477292600329980778179279958437617485120750195031411976094327064581 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280) * (2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000 : Int) = (2595873826054615173092218891052006537000127410363732914330232241270633710757267590865389683140498603855565133160297474297899782086350481561172965385411584052520858717982755083 : Int) * 26973522567366197640019326203512044884388805660572147674853811676164368150335276689858198614580101329557853139657128514335264302537587138985026282057161276129280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) / q11EdgeS000G015082P04LogDown)) + ((q11EdgeS000G015082P04LogK : Rat) * L2.hi)) = N3.frac (2595873826054615173092218891052006537000127410363732914330232241270633710757267590865389683140498603855565133160297474297899782086350481561172965385411584052520858717982755083) (2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109546869824 : Int) * 7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000 ≤ (7787621467681174928702123984752576718318515736934068548630678077330795944968302562741894118219643190322642344895688799152613856009285149434438268129318957694431610187500152031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2961635735353934205629409596291941615282077815906125015524166993583890565281735296554653154009867735190320642325277242858551421936772197664168989195312912366996727852282413056 rfl
  have hInt115 : (7787621467681174928702123984752576718318515736934068548630678077330795944968302562741894118219643190322642344895688799152613856009285149434438268129318957694431610187500152031 : Int) * 1099511627776 < ((1109546869824 : Int)+1) * 7717186708650454799657628880551923241917268465205807020622390272950468487835486418683490356802015684954982702157152704525546351205135480590350994698665984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4755550973296520594028219284259981626635190649299682005098223279366577922553751122128837202792147949764662059831875461666994929268363282926182005503353071633003272147717586943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogK : Rat) * L2.lo))) = N3.frac (1109546869824) 1099511627776 := root129_rdn_cert (1109546869824 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109546871318 : Int)-1) * 2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000 < (2595873826054615173092218891052006537000127410363732914330232241270633710757267590865389683140498603855565133160297474297899782086350481561172965385411584052520858717982755083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2340028067477532531260128155855882847140290793726533264149249466027774035377312520027646019833874101361121048557011846637788388522385455204228738376125069202539564406467985407 rfl
  have hInt119 : (2595873826054615173092218891052006537000127410363732914330232241270633710757267590865389683140498603855565133160297474297899782086350481561172965385411584052520858717982755083 : Int) * 1099511627776 ≤ (1109546871318 : Int) * 2572395569550151599885876293517307747305756155068602340207463424316822829278495472894496785600671894984994234052384234841848783735045160196783664899555328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232367502072619068625748137661424900165465361342069076058213958289048793901182952866850765766797793623873185495372388204060395212659704992554926523430258797460435593532014592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) / q11EdgeS000G015082P04LogDown)) + ((q11EdgeS000G015082P04LogK : Rat) * L2.hi))) = N3.frac (1109546871318) 1099511627776 := root129_rup_cert (1109546871318 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P04LogPositive.lo = N3.frac (17336669841) (17179869184) := rfl
  have hBridge122 : q11EdgeS000G015082P04LogPositive.hi = N3.frac (554773435659) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109546869824 : Int) * 17179869184 = (17336669841 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogK : Rat) * L2.lo))) = q11EdgeS000G015082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109546871318 : Int) * 549755813888 = (554773435659 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P04LogY * q11EdgeS000G015082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P04LogY) * q11EdgeS000G015082P04LogP6) / ((1 : Rat) - (q11EdgeS000G015082P04LogY ^ 2))))) + ((q11EdgeS000G015082P04LogUp - q11EdgeS000G015082P04LogDown) / q11EdgeS000G015082P04LogDown)) + ((q11EdgeS000G015082P04LogK : Rat) * L2.hi))) = q11EdgeS000G015082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P04LogValue : QI := ⟨((17336669841 : Rat) / 17179869184), ((554773435659 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P04LogValue_exact : logI q11EdgeS000G015082P04LogArgument = q11EdgeS000G015082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P04LogArgument q11EdgeS000G015082P04LogK q11EdgeS000G015082P04LogPositive q11EdgeS000G015082P04LogValue q11EdgeS000G015082P04LogK_exact q11EdgeS000G015082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04LogArgument = N3.frac (68599517240890454355880010137058350587397241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (68599517240890454355880010137058350587397241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68599517240890454355880010137058350587397240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P04LogPositive.lo = N3.frac (17336669841) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G015082P04LogPositive.hi = N3.frac (554773435659) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082P04LogValue.lo = N3.frac (17336669841) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G015082P04LogValue.hi = N3.frac (554773435659) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17336669841 : Int) * 17179869184 = (17336669841 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G015082P04LogPositive.lo = q11EdgeS000G015082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554773435659 : Int) * 549755813888 = (554773435659 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082P04LogPositive.hi = q11EdgeS000G015082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P04AtanMagnitude : Rat := ((8281363800732348589579 : Rat) / 136128030950000000000)
def q11EdgeS000G015082P04AtanReduced : Rat := ((136128030950000000000 : Rat) / 8281363800732348589579)
def q11EdgeS000G015082P04AtanRatio : Rat := ((136128030950000000000 : Rat) / 8281363800732348589579)
def q11EdgeS000G015082P04AtanDown : Rat := ((18073635755 : Rat) / 1099511627776)
def q11EdgeS000G015082P04AtanUp : Rat := ((4518408939 : Rat) / 274877906944)
def q11EdgeS000G015082P04AtanIndex : Nat := 0
theorem q11EdgeS000G015082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P04AtanArgument = q11EdgeS000G015082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P04AtanArgument = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (8281363800732348589579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281363800732348589579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P04AtanMagnitude = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281363800732348589579 : Int) * 136128030950000000000 = (8281363800732348589579 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082P04AtanArgument = q11EdgeS000G015082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P04AtanMagnitude = q11EdgeS000G015082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P04AtanMagnitude = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (8281363800732348589579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8145235769782348589578 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (8281363800732348589579 : Int) = (136128030950000000000 : Int) * 1 * (8281363800732348589579 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P04AtanMagnitude) = N3.frac (136128030950000000000) (8281363800732348589579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P04AtanReduced = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hInt14 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 8281363800732348589579 = (136128030950000000000 : Int) * 8281363800732348589579 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P04AtanMagnitude) = q11EdgeS000G015082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P04AtanIndex_exact : atIdx q11EdgeS000G015082P04AtanReduced = q11EdgeS000G015082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P04AtanReduced = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8281363800732348589579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281363800732348589578 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 8281363800732348589579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7192339553132348589578 rfl
  have hBridge13 : q11EdgeS000G015082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P04AtanIndex]
theorem q11EdgeS000G015082P04AtanRatio_exact : (q11EdgeS000G015082P04AtanReduced - (q11EdgeS000G015082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P04AtanReduced * ((q11EdgeS000G015082P04AtanIndex : Rat) / 4)) = q11EdgeS000G015082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P04AtanReduced = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 8281363800732348589579) * (8281363800732348589579 : Int) = (136128030950000000000 : Int) * 8281363800732348589579 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P04AtanReduced - ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (8281363800732348589579) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8281363800732348589579 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P04AtanReduced * ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P04AtanReduced * ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (8281363800732348589579 : Int) = (136128030950000000000 : Int) * 8281363800732348589579 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P04AtanReduced - ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P04AtanReduced * ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (8281363800732348589579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P04AtanRatio = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hInt35 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8281363800732348589579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 8281363800732348589579 = (136128030950000000000 : Int) * 8281363800732348589579 := rfl
  have hBridge38 : ((q11EdgeS000G015082P04AtanReduced - ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P04AtanReduced * ((q11EdgeS000G015082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P04AtanDown_exact : rdn q11EdgeS000G015082P04AtanRatio = q11EdgeS000G015082P04AtanDown := by
  have hBridge1 : q11EdgeS000G015082P04AtanRatio = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hInt2 : 0 < (8281363800732348589579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18073635755 : Int) * 8281363800732348589579 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6697337013461165202855 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((18073635755 : Int)+1) * 8281363800732348589579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1584026787271183386723 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P04AtanRatio) = N3.frac (18073635755) 1099511627776 := root129_rdn_cert (18073635755 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18073635755 : Int) * 1099511627776 = (18073635755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P04AtanRatio) = q11EdgeS000G015082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P04AtanUp_exact : rup q11EdgeS000G015082P04AtanRatio = q11EdgeS000G015082P04AtanUp := by
  have hBridge1 : q11EdgeS000G015082P04AtanRatio = N3.frac (136128030950000000000) (8281363800732348589579) := rfl
  have hInt2 : 0 < (8281363800732348589579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18073635756 : Int)-1) * 8281363800732348589579 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6697337013461165202854 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (18073635756 : Int) * 8281363800732348589579 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584026787271183386724 rfl
  have hBridge5 : (rup q11EdgeS000G015082P04AtanRatio) = N3.frac (18073635756) 1099511627776 := root129_rup_cert (18073635756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P04AtanUp = N3.frac (4518408939) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18073635756 : Int) * 274877906944 = (4518408939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P04AtanRatio) = q11EdgeS000G015082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P04AtanH0 : Rat := ((255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS000G015082P04AtanH1 : Rat := ((70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513 : Rat) / (99 * 2 ^ 320))
def q11EdgeS000G015082P04AtanH2 : Rat := ((174884106888952396997474464786727802773437383245539527102663244009998850699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G015082P04AtanH3 : Rat := ((144658261268146506082637795571988514872190375565199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G015082P04AtanH4 : Rat := ((13295244108976281191987711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G015082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P04AtanP1 : Rat := ((326656309404414420025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082P04AtanP2 : Rat := ((106704344473712524667035398574157121000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082P04AtanP3 : Rat := ((34855647363200256419289501792375654882643013235816507037515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082P04AtanP4 : Rat := ((11385817129564704602763217285684562855356793304543600427028509843226337401250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082P04AtanP5 : Rat := ((3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082P04AtanP6 : Rat := ((1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082P04AtanH6_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 6 0 = q11EdgeS000G015082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P04AtanH5_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 5 1 = q11EdgeS000G015082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-326656309404414420025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH6)) = q11EdgeS000G015082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 5 0 q11EdgeS000G015082P04AtanH6 q11EdgeS000G015082P04AtanH5 q11EdgeS000G015082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3b2ed41ce8e5087 : q11EdgeS000G015082P04AtanH4 = N3.frac (13295244108976281191987711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanH4_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 4 2 = q11EdgeS000G015082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH4 = N3.frac (13295244108976281191987711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3b2ed41ce8e5087
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-326656309404414420025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-326656309404414420025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH5) = N3.frac (-326656309404414420025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-326656309404414420025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295244108976281191987711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH5)) = N3.frac (13295244108976281191987711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295244108976281191987711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295244108976281191987711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH5)) = q11EdgeS000G015082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 4 1 q11EdgeS000G015082P04AtanH5 q11EdgeS000G015082P04AtanH4 q11EdgeS000G015082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7715b86a1f8fc3e9 : q11EdgeS000G015082P04AtanH3 = N3.frac (144658261268146506082637795571988514872190375565199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanH3_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 3 3 = q11EdgeS000G015082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH3 = N3.frac (144658261268146506082637795571988514872190375565199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7715b86a1f8fc3e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH4 = N3.frac (13295244108976281191987711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3b2ed41ce8e5087
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-326656309404414420025 : Int) * (13295244108976281191987711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4342975373268974218143266703357724820992312775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH4) = N3.frac (-4342975373268974218143266703357724820992312775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4342975373268974218143266703357724820992312775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144658261268146506082637795571988514872190375565199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH4)) = N3.frac (144658261268146506082637795571988514872190375565199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144658261268146506082637795571988514872190375565199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144658261268146506082637795571988514872190375565199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH4)) = q11EdgeS000G015082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 3 2 q11EdgeS000G015082P04AtanH4 q11EdgeS000G015082P04AtanH3 q11EdgeS000G015082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00148ac33d510662 : q11EdgeS000G015082P04AtanH2 = N3.frac (174884106888952396997474464786727802773437383245539527102663244009998850699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanH2_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 2 4 = q11EdgeS000G015082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH2 = N3.frac (174884106888952396997474464786727802773437383245539527102663244009998850699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00148ac33d510662
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH3 = N3.frac (144658261268146506082637795571988514872190375565199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7715b86a1f8fc3e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-326656309404414420025 : Int) * (144658261268146506082637795571988514872190375565199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-6750504821530326254397557364226058696704509029349950275153983594101425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH3) = N3.frac (-6750504821530326254397557364226058696704509029349950275153983594101425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-6750504821530326254397557364226058696704509029349950275153983594101425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174884106888952396997474464786727802773437383245539527102663244009998850699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH3)) = N3.frac (174884106888952396997474464786727802773437383245539527102663244009998850699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174884106888952396997474464786727802773437383245539527102663244009998850699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174884106888952396997474464786727802773437383245539527102663244009998850699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH3)) = q11EdgeS000G015082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 2 3 q11EdgeS000G015082P04AtanH3 q11EdgeS000G015082P04AtanH2 q11EdgeS000G015082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51b61a6dec6118a5 : q11EdgeS000G015082P04AtanH1 = N3.frac (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanH1_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 1 5 = q11EdgeS000G015082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH1 = N3.frac (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51b61a6dec6118a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH2 = N3.frac (174884106888952396997474464786727802773437383245539527102663244009998850699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_00148ac33d510662
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-326656309404414420025 : Int) * (174884106888952396997474464786727802773437383245539527102663244009998850699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-11425399385966463507796696340110032661624565705953729691571991875941781624553230099470530169495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH2) = N3.frac (-11425399385966463507796696340110032661624565705953729691571991875941781624553230099470530169495) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-11425399385966463507796696340110032661624565705953729691571991875941781624553230099470530169495 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH2)) = N3.frac (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH2)) = q11EdgeS000G015082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 1 4 q11EdgeS000G015082P04AtanH2 q11EdgeS000G015082P04AtanH1 q11EdgeS000G015082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e2e17b71d454684 : q11EdgeS000G015082P04AtanH0 = N3.frac (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanH0_exact : hsum (-q11EdgeS000G015082P04AtanDown ^ 2) 0 6 = q11EdgeS000G015082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge8 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (-326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P04AtanH0 = N3.frac (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e2e17b71d454684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P04AtanH1 = N3.frac (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51b61a6dec6118a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-326656309404414420025 : Int) * (70476146786004066255527919607255109749227624672063587678560801066257309169136584920658278338737513 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-23021478010159871170080803307375680830235512467665239987837526339332779547371864832100777673123825991995068810605897825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH1) = N3.frac (-23021478010159871170080803307375680830235512467665239987837526339332779547371864832100777673123825991995068810605897825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-23021478010159871170080803307375680830235512467665239987837526339332779547371864832100777673123825991995068810605897825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH1)) = N3.frac (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P04AtanDown ^ 2)) * q11EdgeS000G015082P04AtanH1)) = q11EdgeS000G015082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P04AtanDown ^ 2) 0 5 q11EdgeS000G015082P04AtanH1 q11EdgeS000G015082P04AtanH0 q11EdgeS000G015082P04AtanH1_exact hBridge33
theorem q11EdgeS000G015082P04AtanP0_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_accae6e2f753441e : q11EdgeS000G015082P04AtanP1 = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP1_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP1 = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_accae6e2f753441e
  have hBridge2 : q11EdgeS000G015082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP0 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326656309404414420025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (326656309404414420025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP0 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 0 q11EdgeS000G015082P04AtanP0 q11EdgeS000G015082P04AtanP1 q11EdgeS000G015082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9af09dce1fcceb8f : q11EdgeS000G015082P04AtanP2 = N3.frac (106704344473712524667035398574157121000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP2_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP2 = N3.frac (106704344473712524667035398574157121000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9af09dce1fcceb8f
  have hBridge2 : q11EdgeS000G015082P04AtanP1 = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_accae6e2f753441e
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326656309404414420025 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106704344473712524667035398574157121000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP1 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (106704344473712524667035398574157121000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106704344473712524667035398574157121000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106704344473712524667035398574157121000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP1 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 1 q11EdgeS000G015082P04AtanP1 q11EdgeS000G015082P04AtanP2 q11EdgeS000G015082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7123ce7576d2c9c : q11EdgeS000G015082P04AtanP3 = N3.frac (34855647363200256419289501792375654882643013235816507037515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP3_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP3 = N3.frac (34855647363200256419289501792375654882643013235816507037515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7123ce7576d2c9c
  have hBridge2 : q11EdgeS000G015082P04AtanP2 = N3.frac (106704344473712524667035398574157121000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9af09dce1fcceb8f
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106704344473712524667035398574157121000625 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34855647363200256419289501792375654882643013235816507037515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP2 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (34855647363200256419289501792375654882643013235816507037515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34855647363200256419289501792375654882643013235816507037515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34855647363200256419289501792375654882643013235816507037515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP2 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 2 q11EdgeS000G015082P04AtanP2 q11EdgeS000G015082P04AtanP3 q11EdgeS000G015082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d610cce6cf9b4706 : q11EdgeS000G015082P04AtanP4 = N3.frac (11385817129564704602763217285684562855356793304543600427028509843226337401250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP4_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP4 = N3.frac (11385817129564704602763217285684562855356793304543600427028509843226337401250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d610cce6cf9b4706
  have hBridge2 : q11EdgeS000G015082P04AtanP3 = N3.frac (34855647363200256419289501792375654882643013235816507037515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7123ce7576d2c9c
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34855647363200256419289501792375654882643013235816507037515625 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11385817129564704602763217285684562855356793304543600427028509843226337401250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP3 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (11385817129564704602763217285684562855356793304543600427028509843226337401250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11385817129564704602763217285684562855356793304543600427028509843226337401250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11385817129564704602763217285684562855356793304543600427028509843226337401250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP3 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 3 q11EdgeS000G015082P04AtanP3 q11EdgeS000G015082P04AtanP4 q11EdgeS000G015082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbfce419b04fd724 : q11EdgeS000G015082P04AtanP5 = N3.frac (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP5_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP5 = N3.frac (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbfce419b04fd724
  have hBridge2 : q11EdgeS000G015082P04AtanP4 = N3.frac (11385817129564704602763217285684562855356793304543600427028509843226337401250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d610cce6cf9b4706
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11385817129564704602763217285684562855356793304543600427028509843226337401250390625 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP4 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP4 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 4 q11EdgeS000G015082P04AtanP4 q11EdgeS000G015082P04AtanP5 q11EdgeS000G015082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1fdb5dc6d29d9feb : q11EdgeS000G015082P04AtanP6 = N3.frac (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanP6_exact : (q11EdgeS000G015082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P04AtanP6 = N3.frac (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1fdb5dc6d29d9feb
  have hBridge2 : q11EdgeS000G015082P04AtanP5 = N3.frac (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbfce419b04fd724
  have hBridge3 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18073635755 : Int) * (18073635755 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (326656309404414420025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P04AtanDown ^ 2) = (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanDown) := pow_two q11EdgeS000G015082P04AtanDown
  have hBridge10 : (q11EdgeS000G015082P04AtanDown ^ 2) = N3.frac (326656309404414420025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3719249003097169813177564052143652371602528201182900973764760227180561169469487501302345559414072265625 : Int) * (326656309404414420025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P04AtanP5 * (q11EdgeS000G015082P04AtanDown ^ 2)) = N3.frac (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P04AtanP5 * (q11EdgeS000G015082P04AtanDown ^ 2)) = q11EdgeS000G015082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P04AtanDown ^ 2) 5 q11EdgeS000G015082P04AtanP5 q11EdgeS000G015082P04AtanP6 q11EdgeS000G015082P04AtanP5_exact hBridge19
def q11EdgeS000G015082P04AtanSeries : QI := ⟨((72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Rat) / (1287 * 2 ^ 520)), ((72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS000G015082P04AtanShifted : QI := ⟨((72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Rat) / (1287 * 2 ^ 520)), ((72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS000G015082P04AtanPositive : QI := ⟨((654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Rat) / (122737884521484375 * 2 ^ 520)), ((654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G015082P04AtanValue : QI := ⟨((1709036818013 : Rat) / 1099511627776), ((1709036818015 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c8d56ac156575fc3 : q11EdgeS000G015082P04AtanSeries.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ff1816909cc5f0b : q11EdgeS000G015082P04AtanSeries.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanSeries_exact : atser q11EdgeS000G015082P04AtanRatio = q11EdgeS000G015082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P04AtanRatio q11EdgeS000G015082P04AtanDown q11EdgeS000G015082P04AtanUp q11EdgeS000G015082P04AtanH0 q11EdgeS000G015082P04AtanP6 q11EdgeS000G015082P04AtanSeries
    q11EdgeS000G015082P04AtanDown_exact q11EdgeS000G015082P04AtanUp_exact q11EdgeS000G015082P04AtanH0_exact q11EdgeS000G015082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04AtanDown = N3.frac (18073635755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P04AtanUp = N3.frac (4518408939) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G015082P04AtanH0 = N3.frac (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e2e17b71d454684
  have hBridge7 : q11EdgeS000G015082P04AtanP6 = N3.frac (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1fdb5dc6d29d9feb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (18073635755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18073635755 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (18073635755 : Int) * (255619716452593790504765917224990799877810637977625462530247438771184781800119906403502789197060521486162418956491395946399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (4619977646960560894557916779462964100217647977671772449585092878372058536054520403661601468074220782031250832989332683126699029896245 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) = N3.frac (4619977646960560894557916779462964100217647977671772449585092878372058536054520403661601468074220782031250832989332683126699029896245) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18073635755 : Int) * (1214916153107768988034903993599471189976742309113668088307591826332886836226040161602095418253915560530906292251172119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) = N3.frac (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat)) = N3.frac (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((4619977646960560894557916779462964100217647977671772449585092878372058536054520403661601468074220782031250832989332683126699029896245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) - ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat))) = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((4619977646960560894557916779462964100217647977671772449585092878372058536054520403661601468074220782031250832989332683126699029896245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21957952024135627950427808006711693648256047416418053920038589070355814055583788726797609834275647943562254746185263853159119873046875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (72607733424889805850049158593594879705235040394691736672291113772097522847510504784989899967485166970640458110172064104211469153529320338675310147306760859185 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) + ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat))) = N3.frac (72607733424889805850049158593594879705235040394691736672291113772097522847510504784989899967485166970640458110172064104211469153529320338675310147306760859185) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4518408939 : Int) * 1099511627776 - (18073635755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082P04AtanUp - q11EdgeS000G015082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((72607733424889805850049158593594879705235040394691736672291113772097522847510504784989899967485166970640458110172064104211469153529320338675310147306760859185 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) + ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P04AtanUp - q11EdgeS000G015082P04AtanDown)) = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P04AtanSeries.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d56ac156575fc3
  have hBridge52 : q11EdgeS000G015082P04AtanSeries.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff1816909cc5f0b
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) - ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat))) = q11EdgeS000G015082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanH0) + ((q11EdgeS000G015082P04AtanDown * q11EdgeS000G015082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P04AtanUp - q11EdgeS000G015082P04AtanDown)) = q11EdgeS000G015082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_88bf623834bfa70e : q11EdgeS000G015082P04AtanShifted.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c87b05580df824a2 : q11EdgeS000G015082P04AtanShifted.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanShifted_exact : atanS q11EdgeS000G015082P04AtanReduced = q11EdgeS000G015082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P04AtanReduced q11EdgeS000G015082P04AtanRatio q11EdgeS000G015082P04AtanIndex q11EdgeS000G015082P04AtanSeries q11EdgeS000G015082P04AtanShifted
    q11EdgeS000G015082P04AtanIndex_exact q11EdgeS000G015082P04AtanRatio_exact q11EdgeS000G015082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04AtanSeries.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8d56ac156575fc3
  have hBridge5 : q11EdgeS000G015082P04AtanSeries.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ff1816909cc5f0b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P04AtanSeries.lo) = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P04AtanSeries.hi) = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P04AtanShifted.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88bf623834bfa70e
  have hBridge17 : q11EdgeS000G015082P04AtanShifted.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c87b05580df824a2
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P04AtanSeries.lo) = q11EdgeS000G015082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P04AtanSeries.hi) = q11EdgeS000G015082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90b0489220756f46 : q11EdgeS000G015082P04AtanPositive.lo = N3.frac (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f86e1410b64d92d4 : q11EdgeS000G015082P04AtanPositive.hi = N3.frac (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P04AtanPositive_exact : atanP q11EdgeS000G015082P04AtanMagnitude = q11EdgeS000G015082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P04AtanMagnitude q11EdgeS000G015082P04AtanReduced q11EdgeS000G015082P04AtanShifted q11EdgeS000G015082P04AtanPositive
    q11EdgeS000G015082P04AtanReduced_exact q11EdgeS000G015082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04AtanMagnitude = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (8281363800732348589579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8145235769782348589578 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P04AtanShifted.lo = N3.frac (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88bf623834bfa70e
  have hBridge24 : q11EdgeS000G015082P04AtanShifted.hi = N3.frac (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c87b05580df824a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (72607733428907496234305840595382995339978845430190182481900931643253257854548358212850938320580000925283172277054761364564719477195761883374554170495956315697 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P04AtanShifted.hi) = N3.frac (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (72607733424889805850044810919094100850900855688706407756948759074709072072834337144353969516302161380472552183424877525918643827089575656432384641571897577935 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P04AtanShifted.lo) = N3.frac (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P04AtanPositive.lo = N3.frac (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90b0489220756f46
  have hBridge46 : q11EdgeS000G015082P04AtanPositive.hi = N3.frac (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86e1410b64d92d4
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P04AtanShifted.hi) = q11EdgeS000G015082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P04AtanShifted.lo) = q11EdgeS000G015082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P04AtanValue_exact : atanI q11EdgeS000G015082P04AtanArgument = q11EdgeS000G015082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P04AtanArgument q11EdgeS000G015082P04AtanMagnitude q11EdgeS000G015082P04AtanPositive q11EdgeS000G015082P04AtanValue
    q11EdgeS000G015082P04AtanMagnitude_exact q11EdgeS000G015082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04AtanArgument = N3.frac (8281363800732348589579) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (8281363800732348589579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281363800732348589579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P04AtanPositive.lo = N3.frac (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90b0489220756f46
  have hBridge10 : q11EdgeS000G015082P04AtanPositive.hi = N3.frac (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f86e1410b64d92d4
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1709036818013 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326047727613782639315622193348321372563781992885543232398738051321172196657632618381355980669384853018159665680141476582409226622145276412305378054567158628587535535676850176 rfl
  have hInt13 : (654829100615937854004540173935174875768479237782500626255500956405140462673063508887719925637744551419775895705300280476933179355613677844504991400841639288909349256053781151 : Int) * 1099511627776 < ((1709036818013 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95237643622450819355075320633390638326499838440199206007761547752800222939648996832120880212959012007159450567075504556477034295310173673658003446185532571412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P04AtanPositive.lo) = N3.frac (1709036818013) 1099511627776 := root129_rdn_cert (1709036818013 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1709036818015 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326047729930279347460192560015418802546852679105065800817443949992124881432952745789005063281217210728928470292918522326233955424328677287817843534468742243696921888300204031 rfl
  have hInt17 : (654829100616321010819720810927415698679458723824764435211791829040672390824808418865482763428887949503702569187952764786061514023964686821219755950603711569719605921858325857 : Int) * 1099511627776 ≤ (1709036818015 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95237641305954111210504953966293208343429152220676637589055649081847538164328869424471797601126654296390645954298458812652305493126772798145537966283948956303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G015082P04AtanPositive.hi) = N3.frac (1709036818015) 1099511627776 := root129_rup_cert (1709036818015 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P04AtanValue.lo = N3.frac (1709036818013) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P04AtanValue.hi = N3.frac (1709036818015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709036818013 : Int) * 1099511627776 = (1709036818013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P04AtanPositive.lo) = q11EdgeS000G015082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709036818015 : Int) * 1099511627776 = (1709036818015 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P04AtanPositive.hi) = q11EdgeS000G015082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P04 : EV := ⟨⟨((-427792266627 : Rat) / 549755813888), ((-53474033251 : Rat) / 68719476736)⟩, ⟨((17336669841 : Rat) / 34359738368), ((554773435659 : Rat) / 1099511627776)⟩, ⟨((1709036818013 : Rat) / 1099511627776), ((1709036818015 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P04AtU_exact : edge q11EdgeS000G015082P04U q11EdgeS000G015082Y = q11EdgeS000G015082P04 := by
  refine q11Edge082_exact q11EdgeS000G015082P04U q11EdgeS000G015082Y q11EdgeS000G015082P04LogArgument q11EdgeS000G015082P04AtanArgument q11EdgeS000G015082P04LogValue q11EdgeS000G015082P04AtanValue q11EdgeS000G015082P04
    q11EdgeS000G015082P04LogArgument_exact q11EdgeS000G015082P04AtanArgument_exact q11EdgeS000G015082P04LogValue_exact q11EdgeS000G015082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P04U = N3.frac (8281363800732348589579) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (8281363800732348589579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8281363800732348589579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P04LogValue.lo = N3.frac (17336669841) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G015082P04LogValue.hi = N3.frac (554773435659) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (17336669841 : Int) * (34359738368 : Int) = (17336669841 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) = N3.frac (17336669841) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554773435659 : Int) * (1099511627776 : Int) = (554773435659 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) = N3.frac (554773435659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P04AtanValue.lo = N3.frac (1709036818013) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P04AtanValue.hi = N3.frac (1709036818015) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((17336669841 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-17023068527 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) - (1 : Rat)) = N3.frac (-17023068527) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5924930170106046000041820160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8281363800732348589579 : Int) * (-17023068527 : Int) * (5924930170106046000041820160000 : Int) = (-4861180119892549752622590175177 : Int) * 5000706731023829605000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4861180119892549752622590175177) (5924930170106046000041820160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1709036818013 : Int) * (8591148746653766700060639232 : Int) = (363512213839317471097421875 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.lo) = N3.frac (363512213839317471097421875) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5924930170106046000041820160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171822974933075334001212784640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4861180119892549752622590175177 : Int) * 8591148746653766700060639232 + (363512213839317471097421875 : Int) * 5924930170106046000041820160000) * (171822974933075334001212784640000 : Int) = (-133703979200097593404106677580133 : Int) * 5924930170106046000041820160000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.lo)) = N3.frac (-133703979200097593404106677580133) (171822974933075334001212784640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554773435659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-544738192117 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) - (1 : Rat)) = N3.frac (-544738192117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8281363800732348589579 : Int) * (-544738192117 : Int) * (5498335197858410688038809108480000 : Int) = (-4511175145074107411286699286148743 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4511175145074107411286699286148743) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1709036818015 : Int) * (8591148746653766700060639232 : Int) = (363512213839742871194140625 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.hi) = N3.frac (363512213839742871194140625) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498335197858410688038809108480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4511175145074107411286699286148743 : Int) * 8591148746653766700060639232 + (363512213839742871194140625 : Int) * 5498335197858410688038809108480000) * (5498335197858410688038809108480000 : Int) = (-4278527328216671973722449286148743 : Int) * 5498335197858410688038809108480000 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.hi)) = N3.frac (-4278527328216671973722449286148743) (5498335197858410688038809108480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171822974933075334001212784640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-855584533254 : Int) * 171822974933075334001212784640000 ≤ (-133703979200097593404106677580133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1250186438262586868780909985792 rfl
  have hInt80 : (-133703979200097593404106677580133 : Int) * 1099511627776 < ((-855584533254 : Int)+1) * 171822974933075334001212784640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170572788494812747132431874654207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.lo))) = N3.frac (-855584533254) 1099511627776 := root129_rdn_cert (-855584533254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498335197858410688038809108480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-855584532016 : Int)-1) * 5498335197858410688038809108480000 < (-4278527328216671973722449286148743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674192104066557965844160217874431 rfl
  have hInt84 : (-4278527328216671973722449286148743 : Int) * 1099511627776 ≤ (-855584532016 : Int) * 5498335197858410688038809108480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4824143093791852722194648890605568 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.hi))) = N3.frac (-855584532016) 1099511627776 := root129_rup_cert (-855584532016 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P04.g.lo = N3.frac (-427792266627) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-855584533254 : Int) * 549755813888 = (-427792266627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.lo))) = q11EdgeS000G015082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P04.g.hi = N3.frac (-53474033251) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-855584532016 : Int) * 68719476736 = (-53474033251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P04AtanValue.hi))) = q11EdgeS000G015082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P04.l.lo = N3.frac (17336669841) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17336669841 : Int) * 34359738368 = (17336669841 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.lo) = q11EdgeS000G015082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P04.l.hi = N3.frac (554773435659) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554773435659 : Int) * 1099511627776 = (554773435659 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P04LogValue.hi) = q11EdgeS000G015082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P04.a.lo = N3.frac (1709036818013) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709036818013 : Int) * 1099511627776 = (1709036818013 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P04AtanValue.lo = q11EdgeS000G015082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P04.a.hi = N3.frac (1709036818015) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709036818015 : Int) * 1099511627776 = (1709036818015 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P04AtanValue.hi = q11EdgeS000G015082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P04_exact : edge (q11EdgeS000G015082X - pinnedEdge 4) q11EdgeS000G015082Y = q11EdgeS000G015082P04 := by
  rw [q11EdgeS000G015082P04U_exact]
  exact q11EdgeS000G015082P04AtU_exact

end Li2Lean.P0.Q11Data
end
