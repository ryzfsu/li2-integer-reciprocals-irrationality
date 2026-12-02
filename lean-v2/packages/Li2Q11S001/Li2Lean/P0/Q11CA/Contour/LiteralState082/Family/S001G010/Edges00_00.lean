/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082P00U : Rat := ((673687187616270164199 : Rat) / 312969296311169005000)
def q11EdgeS001G010082P00LogArgument : Rat := ((454623500753757527057450001707862421311601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082P00AtanArgument : Rat := ((673687187616270164199 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082P00U_exact : q11EdgeS001G010082X - pinnedEdge 0 = q11EdgeS001G010082P00U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (8 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (673687187616270164199 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 0) = N3.frac (673687187616270164199) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P00U = N3.frac (673687187616270164199) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673687187616270164199 : Int) * 312969296311169005000 = (673687187616270164199 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 0) = q11EdgeS001G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P00LogArgument_exact : q11EdgeS001G010082P00U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P00LogArgument := by
  have hBridge1 : q11EdgeS001G010082P00U = N3.frac (673687187616270164199) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673687187616270164199 : Int) * (673687187616270164199 : Int) * (97949780433508304960567109672690025000000 : Int) = (453854426758319596082293751707862421311601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082P00U * q11EdgeS001G010082P00U) = N3.frac (453854426758319596082293751707862421311601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00U ^ 2) = (q11EdgeS001G010082P00U * q11EdgeS001G010082P00U) := pow_two q11EdgeS001G010082P00U
  have hBridge8 : (q11EdgeS001G010082P00U ^ 2) = N3.frac (453854426758319596082293751707862421311601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((453854426758319596082293751707862421311601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P00U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P00LogArgument = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 = (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P00U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P00AtanArgument_exact : q11EdgeS001G010082P00U / q11EdgeS001G010082Y = q11EdgeS001G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P00U = N3.frac (673687187616270164199) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673687187616270164199 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (673687187616270164199 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P00U / q11EdgeS001G010082Y) = N3.frac (673687187616270164199) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P00AtanArgument = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (673687187616270164199 : Int) * 27732183387500000000 = (673687187616270164199 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P00U / q11EdgeS001G010082Y) = q11EdgeS001G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P00LogK : Int := 2
def q11EdgeS001G010082P00LogDown : Rat := ((159477075627 : Rat) / 137438953472)
def q11EdgeS001G010082P00LogUp : Rat := ((1275816605017 : Rat) / 1099511627776)
def q11EdgeS001G010082P00LogY : Rat := ((22038122155 : Rat) / 296916029099)
theorem q11EdgeS001G010082P00LogK_exact : logRed q11EdgeS001G010082P00LogArgument = q11EdgeS001G010082P00LogK := by
  have hBridge1 : q11EdgeS001G010082P00LogArgument = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10183758686378226937599949654140702248401 : Int) * 454623500753757527057450001707862421311601 + (-47266834130124554370185124163804172350005 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P00LogArgument.num = (454623500753757527057450001707862421311601 : Int) ∧ q11EdgeS001G010082P00LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (10183758686378226937599949654140702248401) (-47266834130124554370185124163804172350005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454623500753757527057450001707862421311601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454623500753757527057450001707862421311601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454623500753757527057450001707862421311601 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454623500753757527057450001707862421311601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P00LogArgument / pow2z (2 : Int)) = N3.frac (454623500753757527057450001707862421311601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391799121734033219842268438690760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391799121734033219842268438690760099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454623500753757527057450001707862421311601 : Int) * 3 ≤ (4 : Int) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203325984674860298196723749639453136065197 rfl
  have hBridge42 : (q11EdgeS001G010082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391799121734033219842268438690760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391799121734033219842268438690760099999999 rfl
  have hInt45 : (2 : Int) * 391799121734033219842268438690760100000000 ≤ (454623500753757527057450001707862421311601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580272258793206141487813127742067063934803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454623500753757527057450001707862421311601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G010082P00LogDown_exact : rdn (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK) = q11EdgeS001G010082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogArgument = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454623500753757527057450001707862421311601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK) = N3.frac (454623500753757527057450001707862421311601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275816605016 : Int) * 391799121734033219842268438690760100000000 ≤ (454623500753757527057450001707862421311601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22740079223128378973300203266466822629376 rfl
  have hInt18 : (454623500753757527057450001707862421311601 : Int) * 1099511627776 < ((1275816605016 : Int)+1) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369059042510904840868968235424293277370623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK)) = N3.frac (1275816605016) 1099511627776 := root129_rdn_cert (1275816605016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P00LogDown = N3.frac (159477075627) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275816605016 : Int) * 137438953472 = (159477075627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK)) = q11EdgeS001G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P00LogUp_exact : rup (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK) = q11EdgeS001G010082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogArgument = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454623500753757527057450001707862421311601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (454623500753757527057450001707862421311601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK) = N3.frac (454623500753757527057450001707862421311601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275816605017 : Int)-1) * 391799121734033219842268438690760100000000 < (454623500753757527057450001707862421311601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22740079223128378973300203266466822629375 rfl
  have hInt18 : (454623500753757527057450001707862421311601 : Int) * 1099511627776 ≤ (1275816605017 : Int) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369059042510904840868968235424293277370624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK)) = N3.frac (1275816605017) 1099511627776 := root129_rup_cert (1275816605017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P00LogUp = N3.frac (1275816605017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275816605017 : Int) * 1099511627776 = (1275816605017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P00LogArgument / pow2z q11EdgeS001G010082P00LogK)) = q11EdgeS001G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P00LogY_exact : logCoordinate q11EdgeS001G010082P00LogDown = q11EdgeS001G010082P00LogY := by
  have hBridge1 : q11EdgeS001G010082P00LogDown = N3.frac (159477075627) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159477075627 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22038122155 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P00LogDown - (1 : Rat)) = N3.frac (22038122155) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159477075627 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (296916029099 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P00LogDown + (1 : Rat)) = N3.frac (296916029099) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22038122155 : Int) * 137438953472 * (296916029099 : Int) = (22038122155 : Int) * 137438953472 * (296916029099 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P00LogDown - (1 : Rat)) / (q11EdgeS001G010082P00LogDown + (1 : Rat))) = N3.frac (22038122155) (296916029099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P00LogDown = ((q11EdgeS001G010082P00LogDown - (1 : Rat)) / (q11EdgeS001G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P00LogDown = N3.frac (22038122155) (296916029099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt23 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22038122155 : Int) * 296916029099 = (22038122155 : Int) * 296916029099 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P00LogDown = q11EdgeS001G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P00LogH0 : Rat := ((528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924 : Rat) / 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099)
def q11EdgeS001G010082P00LogH1 : Rat := ((1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953 : Rat) / 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899)
def q11EdgeS001G010082P00LogH2 : Rat := ((68100455205597925712526164893907586276757344440687542413266976675761824 : Rat) / 339161901453479272888013720977290882563754533574327855513333456557823495)
def q11EdgeS001G010082P00LogH3 : Rat := ((772742930377796040348833978664649083865235860799 : Rat) / 5386018112901586242282866021497514815618691315493)
def q11EdgeS001G010082P00LogH4 : Rat := ((974121521148168678866036 : Rat) / 8727753705255903260428299)
def q11EdgeS001G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P00LogP1 : Rat := ((485678828118701844025 : Rat) / 88159128335918214751801)
def q11EdgeS001G010082P00LogP2 : Rat := ((235883924082755528989091733174935428200625 : Rat) / 7772031908948897896512072181093094972032743601)
def q11EdgeS001G010082P00LogP3 : Rat := ((114563827820553537094418285747160890581905802105217175157515625 : Rat) / 685175558491877318965684284802607843563140471867329001037037285975401)
def q11EdgeS001G010082P00LogP4 : Rat := ((55641225640679173828133900012793896718123620593295284324708909905986024525250390625 : Rat) / 60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201)
def q11EdgeS001G010082P00LogP5 : Rat := ((27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625 : Rat) / 5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001)
def q11EdgeS001G010082P00LogP6 : Rat := ((13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625 : Rat) / 469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801)
theorem q11EdgeS001G010082P00LogH6_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 6 0 = q11EdgeS001G010082P00LogH6 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P00LogH5_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 5 1 = q11EdgeS001G010082P00LogH5 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88159128335918214751801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH6)) = q11EdgeS001G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 5 0 q11EdgeS001G010082P00LogH6 q11EdgeS001G010082P00LogH5 q11EdgeS001G010082P00LogH6_exact hBridge32
theorem q11EdgeS001G010082P00LogH4_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 4 2 = q11EdgeS001G010082P00LogH4 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH4 = N3.frac (974121521148168678866036) (8727753705255903260428299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969750411695100362269811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (1 : Int) * (969750411695100362269811 : Int) = (485678828118701844025 : Int) * 88159128335918214751801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH5) = N3.frac (485678828118701844025) (969750411695100362269811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (969750411695100362269811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8727753705255903260428299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 969750411695100362269811 + (485678828118701844025 : Int) * 9) * (8727753705255903260428299 : Int) = (974121521148168678866036 : Int) * 9 * 969750411695100362269811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH5)) = N3.frac (974121521148168678866036) (8727753705255903260428299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8727753705255903260428299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8727753705255903260428299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (974121521148168678866036 : Int) * 8727753705255903260428299 = (974121521148168678866036 : Int) * 8727753705255903260428299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH5)) = q11EdgeS001G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 4 1 q11EdgeS001G010082P00LogH5 q11EdgeS001G010082P00LogH4 q11EdgeS001G010082P00LogH5_exact hBridge32
theorem q11EdgeS001G010082P00LogH3_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 3 3 = q11EdgeS001G010082P00LogH3 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH3 = N3.frac (772742930377796040348833978664649083865235860799) (5386018112901586242282866021497514815618691315493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH4 = N3.frac (974121521148168678866036) (8727753705255903260428299) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8727753705255903260428299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (769431158985940891754695145928216402231241616499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (974121521148168678866036 : Int) * (769431158985940891754695145928216402231241616499 : Int) = (473110198836449799162690390918954519142034900 : Int) * 88159128335918214751801 * 8727753705255903260428299 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH4) = N3.frac (473110198836449799162690390918954519142034900) (769431158985940891754695145928216402231241616499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (769431158985940891754695145928216402231241616499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5386018112901586242282866021497514815618691315493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 769431158985940891754695145928216402231241616499 + (473110198836449799162690390918954519142034900 : Int) * 7) * (5386018112901586242282866021497514815618691315493 : Int) = (772742930377796040348833978664649083865235860799 : Int) * 7 * 769431158985940891754695145928216402231241616499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH4)) = N3.frac (772742930377796040348833978664649083865235860799) (5386018112901586242282866021497514815618691315493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5386018112901586242282866021497514815618691315493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5386018112901586242282866021497514815618691315493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772742930377796040348833978664649083865235860799 : Int) * 5386018112901586242282866021497514815618691315493 = (772742930377796040348833978664649083865235860799 : Int) * 5386018112901586242282866021497514815618691315493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH4)) = q11EdgeS001G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 3 2 q11EdgeS001G010082P00LogH4 q11EdgeS001G010082P00LogH3 q11EdgeS001G010082P00LogH4_exact hBridge32
theorem q11EdgeS001G010082P00LogH2_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 2 4 = q11EdgeS001G010082P00LogH2 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH2 = N3.frac (68100455205597925712526164893907586276757344440687542413266976675761824) (339161901453479272888013720977290882563754533574327855513333456557823495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH3 = N3.frac (772742930377796040348833978664649083865235860799) (5386018112901586242282866021497514815618691315493) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5386018112901586242282866021497514815618691315493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67832380290695854577602744195458176512750906714865571102666691311564699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (772742930377796040348833978664649083865235860799 : Int) * (67832380290695854577602744195458176512750906714865571102666691311564699 : Int) = (53614982980414226984684139689881952801287545164394262120057072839425 : Int) * 88159128335918214751801 * 5386018112901586242282866021497514815618691315493 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH3) = N3.frac (53614982980414226984684139689881952801287545164394262120057072839425) (67832380290695854577602744195458176512750906714865571102666691311564699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67832380290695854577602744195458176512750906714865571102666691311564699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339161901453479272888013720977290882563754533574327855513333456557823495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67832380290695854577602744195458176512750906714865571102666691311564699 + (53614982980414226984684139689881952801287545164394262120057072839425 : Int) * 5) * (339161901453479272888013720977290882563754533574327855513333456557823495 : Int) = (68100455205597925712526164893907586276757344440687542413266976675761824 : Int) * 5 * 67832380290695854577602744195458176512750906714865571102666691311564699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH3)) = N3.frac (68100455205597925712526164893907586276757344440687542413266976675761824) (339161901453479272888013720977290882563754533574327855513333456557823495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339161901453479272888013720977290882563754533574327855513333456557823495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339161901453479272888013720977290882563754533574327855513333456557823495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68100455205597925712526164893907586276757344440687542413266976675761824 : Int) * 339161901453479272888013720977290882563754533574327855513333456557823495 = (68100455205597925712526164893907586276757344440687542413266976675761824 : Int) * 339161901453479272888013720977290882563754533574327855513333456557823495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH3)) = q11EdgeS001G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 2 3 q11EdgeS001G010082P00LogH3 q11EdgeS001G010082P00LogH2 q11EdgeS001G010082P00LogH3_exact hBridge32
theorem q11EdgeS001G010082P00LogH1_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 1 5 = q11EdgeS001G010082P00LogH1 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH1 = N3.frac (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953) (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH2 = N3.frac (68100455205597925712526164893907586276757344440687542413266976675761824) (339161901453479272888013720977290882563754533574327855513333456557823495) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339161901453479272888013720977290882563754533574327855513333456557823495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (68100455205597925712526164893907586276757344440687542413266976675761824 : Int) * (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) = (6614989855720989842227431393959919731434487933466664379209498081257505488702373006099500320 : Int) * 88159128335918214751801 * 339161901453479272888013720977290882563754533574327855513333456557823495 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH2) = N3.frac (6614989855720989842227431393959919731434487933466664379209498081257505488702373006099500320) (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 + (6614989855720989842227431393959919731434487933466664379209498081257505488702373006099500320 : Int) * 3) * (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) = (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953 : Int) * 3 * 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH2)) = N3.frac (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953) (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953 : Int) * 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 = (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953 : Int) * 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH2)) = q11EdgeS001G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 1 4 q11EdgeS001G010082P00LogH2 q11EdgeS001G010082P00LogH1 q11EdgeS001G010082P00LogH2_exact hBridge32
theorem q11EdgeS001G010082P00LogH0_exact : hsum (q11EdgeS001G010082P00LogY ^ 2) 0 6 = q11EdgeS001G010082P00LogH0 := by
  have hBridge1 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt2 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge6 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge8 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P00LogH0 = N3.frac (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924) (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P00LogH1 = N3.frac (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953) (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899) := rfl
  have hInt19 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (485678828118701844025 : Int) * (1999962829648476037306250724899335519987334178580659583257205596318983166371543849090512257953 : Int) * (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) = (971339603384634769645715177302536348030763147417076261504760986308663178546673483138124482535436843234887571780825 : Int) * 88159128335918214751801 * 5980043519378265142392069880516126800767699071941578756633988294713176982648524428253238272899 := rfl
  have hBridge23 : ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH1) = N3.frac (971339603384634769645715177302536348030763147417076261504760986308663178546673483138124482535436843234887571780825) (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 + (971339603384634769645715177302536348030763147417076261504760986308663178546673483138124482535436843234887571780825 : Int) * 1) * (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) = (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924 : Int) * 1 * 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH1)) = N3.frac (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924) (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924 : Int) * 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 = (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924 : Int) * 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P00LogY ^ 2) * q11EdgeS001G010082P00LogH1)) = q11EdgeS001G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 0 5 q11EdgeS001G010082P00LogH1 q11EdgeS001G010082P00LogH0 q11EdgeS001G010082P00LogH1_exact hBridge32
theorem q11EdgeS001G010082P00LogP0_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P00LogP0 := by
  have hBridge1 : q11EdgeS001G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P00LogP1_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P00LogP1 := by
  have hBridge1 : q11EdgeS001G010082P00LogP1 = N3.frac (485678828118701844025) (88159128335918214751801) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (485678828118701844025 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 1 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP0 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485678828118701844025 : Int) * 88159128335918214751801 = (485678828118701844025 : Int) * 88159128335918214751801 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP0 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 0 q11EdgeS001G010082P00LogP0 q11EdgeS001G010082P00LogP1 q11EdgeS001G010082P00LogP0_exact hBridge19
theorem q11EdgeS001G010082P00LogP2_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P00LogP2 := by
  have hBridge1 : q11EdgeS001G010082P00LogP2 = N3.frac (235883924082755528989091733174935428200625) (7772031908948897896512072181093094972032743601) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP1 = N3.frac (485678828118701844025) (88159128335918214751801) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7772031908948897896512072181093094972032743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485678828118701844025 : Int) * (485678828118701844025 : Int) * (7772031908948897896512072181093094972032743601 : Int) = (235883924082755528989091733174935428200625 : Int) * 88159128335918214751801 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP1 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (235883924082755528989091733174935428200625) (7772031908948897896512072181093094972032743601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7772031908948897896512072181093094972032743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7772031908948897896512072181093094972032743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235883924082755528989091733174935428200625 : Int) * 7772031908948897896512072181093094972032743601 = (235883924082755528989091733174935428200625 : Int) * 7772031908948897896512072181093094972032743601 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP1 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 1 q11EdgeS001G010082P00LogP1 q11EdgeS001G010082P00LogP2 q11EdgeS001G010082P00LogP1_exact hBridge19
theorem q11EdgeS001G010082P00LogP3_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P00LogP3 := by
  have hBridge1 : q11EdgeS001G010082P00LogP3 = N3.frac (114563827820553537094418285747160890581905802105217175157515625) (685175558491877318965684284802607843563140471867329001037037285975401) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP2 = N3.frac (235883924082755528989091733174935428200625) (7772031908948897896512072181093094972032743601) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (7772031908948897896512072181093094972032743601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (685175558491877318965684284802607843563140471867329001037037285975401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235883924082755528989091733174935428200625 : Int) * (485678828118701844025 : Int) * (685175558491877318965684284802607843563140471867329001037037285975401 : Int) = (114563827820553537094418285747160890581905802105217175157515625 : Int) * 7772031908948897896512072181093094972032743601 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP2 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (114563827820553537094418285747160890581905802105217175157515625) (685175558491877318965684284802607843563140471867329001037037285975401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (685175558491877318965684284802607843563140471867329001037037285975401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (685175558491877318965684284802607843563140471867329001037037285975401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114563827820553537094418285747160890581905802105217175157515625 : Int) * 685175558491877318965684284802607843563140471867329001037037285975401 = (114563827820553537094418285747160890581905802105217175157515625 : Int) * 685175558491877318965684284802607843563140471867329001037037285975401 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP2 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 2 q11EdgeS001G010082P00LogP2 q11EdgeS001G010082P00LogP3 q11EdgeS001G010082P00LogP2_exact hBridge19
theorem q11EdgeS001G010082P00LogP4_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P00LogP4 := by
  have hBridge1 : q11EdgeS001G010082P00LogP4 = N3.frac (55641225640679173828133900012793896718123620593295284324708909905986024525250390625) (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP3 = N3.frac (114563827820553537094418285747160890581905802105217175157515625) (685175558491877318965684284802607843563140471867329001037037285975401) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (685175558491877318965684284802607843563140471867329001037037285975401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114563827820553537094418285747160890581905802105217175157515625 : Int) * (485678828118701844025 : Int) * (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 : Int) = (55641225640679173828133900012793896718123620593295284324708909905986024525250390625 : Int) * 685175558491877318965684284802607843563140471867329001037037285975401 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP3 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (55641225640679173828133900012793896718123620593295284324708909905986024525250390625) (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55641225640679173828133900012793896718123620593295284324708909905986024525250390625 : Int) * 60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 = (55641225640679173828133900012793896718123620593295284324708909905986024525250390625 : Int) * 60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP3 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 3 q11EdgeS001G010082P00LogP3 q11EdgeS001G010082P00LogP4 q11EdgeS001G010082P00LogP3_exact hBridge19
theorem q11EdgeS001G010082P00LogP5_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P00LogP5 := by
  have hBridge1 : q11EdgeS001G010082P00LogP5 = N3.frac (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625) (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP4 = N3.frac (55641225640679173828133900012793896718123620593295284324708909905986024525250390625) (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55641225640679173828133900012793896718123620593295284324708909905986024525250390625 : Int) * (485678828118701844025 : Int) * (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 : Int) = (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625 : Int) * 60404479993719849923152221015314412128966657292339179359939275704173504875237620487406447201 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP4 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625) (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625 : Int) * 5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 = (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625 : Int) * 5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP4 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 4 q11EdgeS001G010082P00LogP4 q11EdgeS001G010082P00LogP5 q11EdgeS001G010082P00LogP4_exact hBridge19
theorem q11EdgeS001G010082P00LogP6_exact : (q11EdgeS001G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P00LogP6 := by
  have hBridge1 : q11EdgeS001G010082P00LogP6 = N3.frac (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625) (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801) := rfl
  have hBridge2 : q11EdgeS001G010082P00LogP5 = N3.frac (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625) (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001) := rfl
  have hBridge3 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hInt4 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge8 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge10 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge9.trans hBridge8
  have hInt11 : (5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27023765264253326356216075972095937119744933041574987751085009604976507052990996622318284042039072265625 : Int) * (485678828118701844025 : Int) * (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 : Int) = (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625 : Int) * 5325206303830752528017218482265301444795770930324270668769759610885874175485960932448146805266102283897873426159001 * 88159128335918214751801 := rfl
  have hBridge15 : (q11EdgeS001G010082P00LogP5 * (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625) (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625 : Int) * 469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 = (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625 : Int) * 469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 := rfl
  have hBridge19 : (q11EdgeS001G010082P00LogP5 * (q11EdgeS001G010082P00LogY ^ 2)) = q11EdgeS001G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00LogY ^ 2) 5 q11EdgeS001G010082P00LogP5 q11EdgeS001G010082P00LogP6 q11EdgeS001G010082P00LogP5_exact hBridge19
def q11EdgeS001G010082P00LogPositive : QI := ⟨((1687766514499 : Rat) / 1099511627776), ((1687766514501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P00LogPositive_exact : logPos q11EdgeS001G010082P00LogArgument q11EdgeS001G010082P00LogK = q11EdgeS001G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P00LogArgument q11EdgeS001G010082P00LogK q11EdgeS001G010082P00LogDown q11EdgeS001G010082P00LogUp q11EdgeS001G010082P00LogY q11EdgeS001G010082P00LogH0 q11EdgeS001G010082P00LogP6 q11EdgeS001G010082P00LogPositive
    q11EdgeS001G010082P00LogDown_exact q11EdgeS001G010082P00LogUp_exact q11EdgeS001G010082P00LogY_exact q11EdgeS001G010082P00LogH0_exact q11EdgeS001G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00LogDown = N3.frac (159477075627) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G010082P00LogUp = N3.frac (1275816605017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P00LogY = N3.frac (22038122155) (296916029099) := rfl
  have hBridge7 : q11EdgeS001G010082P00LogH0 = N3.frac (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924) (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099) := rfl
  have hBridge8 : q11EdgeS001G010082P00LogP6 = N3.frac (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625) (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159477075627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159477075626 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (296916029099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296916029098 rfl
  have hInt15 : (0 : Int) * 296916029099 ≤ (22038122155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22038122155 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G010082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22038122155 : Int) * (528166763682629135043350344921567379382812085249519872469710962464010206551656805795504658203879562949124356761521924 : Int) * (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) = (11639803656248798529647346121842885800901641242139192604587511728324476723152194003758443607368620703180814624596220364822626220 : Int) * 296916029099 * 527195424079244500273704629744264843034781322102102796208206201477701543373110132312366533721344126105889469189741099 := rfl
  have hBridge21 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0) = N3.frac (11639803656248798529647346121842885800901641242139192604587511728324476723152194003758443607368620703180814624596220364822626220) (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11639803656248798529647346121842885800901641242139192604587511728324476723152194003758443607368620703180814624596220364822626220 : Int) * (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) = (23279607312497597059294692243685771601803282484278385209175023456648953446304388007516887214737241406361629249192440729645252440 : Int) * 1 * 156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) = N3.frac (23279607312497597059294692243685771601803282484278385209175023456648953446304388007516887214737241406361629249192440729645252440) (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139391845703650561805600290510164265645273001658615844817449362349018954226664251849062521967200661335113958197611177976664443852295238270719663198299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22038122155 : Int) * (13124870644897436609154145546109497683116696918894786114746426229684311247675949338072952527300366134439823186529922119140625 : Int) * (139391845703650561805600290510164265645273001658615844817449362349018954226664251849062521967200661335113958197611177976664443852295238270719663198299 : Int) = (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 296916029099 * 469465545954655997221656722295785015156558910998087316561271665159758213578453148128273197074522422717489052598705480361225635603977110801 := rfl
  have hBridge31 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) = N3.frac (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875) (139391845703650561805600290510164265645273001658615844817449362349018954226664251849062521967200661335113958197611177976664443852295238270719663198299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (296916029099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22038122155 : Int) * (22038122155 : Int) * (88159128335918214751801 : Int) = (485678828118701844025 : Int) * 296916029099 * 296916029099 := rfl
  have hBridge36 : (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) = N3.frac (485678828118701844025) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G010082P00LogY ^ 2) = (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogY) := pow_two q11EdgeS001G010082P00LogY
  have hBridge38 : (q11EdgeS001G010082P00LogY ^ 2) = N3.frac (485678828118701844025) (88159128335918214751801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88159128335918214751801 - (485678828118701844025 : Int) * 1) * (88159128335918214751801 : Int) = (87673449507799512907776 : Int) * 1 * 88159128335918214751801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2)) = N3.frac (87673449507799512907776) (88159128335918214751801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (139391845703650561805600290510164265645273001658615844817449362349018954226664251849062521967200661335113958197611177976664443852295238270719663198299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88159128335918214751801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (138623919913678006168742020622152576164574438488079182005368467208621606222295430774811124726676569394476446832508580201334919751618199055026381389824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87673449507799512907776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 88159128335918214751801 * (138623919913678006168742020622152576164574438488079182005368467208621606222295430774811124726676569394476446832508580201334919751618199055026381389824 : Int) = (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 139391845703650561805600290510164265645273001658615844817449362349018954226664251849062521967200661335113958197611177976664443852295238270719663198299 * (87673449507799512907776 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))) = N3.frac (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875) (138623919913678006168742020622152576164574438488079182005368467208621606222295430774811124726676569394476446832508580201334919751618199055026381389824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (138623919913678006168742020622152576164574438488079182005368467208621606222295430774811124726676569394476446832508580201334919751618199055026381389824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * (69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 : Int) = (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 1 * 138623919913678006168742020622152576164574438488079182005368467208621606222295430774811124726676569394476446832508580201334919751618199055026381389824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2)))) = N3.frac (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875) (69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G010082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G010082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G010082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275816605017 : Int) * 137438953472 - (159477075627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275816605016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159477075627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1275816605016 : Int) = (1 : Int) * 1099511627776 * (159477075627 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) / q11EdgeS001G010082P00LogDown) = N3.frac (1) (1275816605016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23279607312497597059294692243685771601803282484278385209175023456648953446304388007516887214737241406361629249192440729645252440 : Int) * 69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 - (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801) * (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) = (340167246045600186894283364828226936399069069903805853988863481210292679873076018725082381207991082936302557365426319781172245158144892491149682615365 : Int) * 156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 * 69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) = N3.frac (340167246045600186894283364828226936399069069903805853988863481210292679873076018725082381207991082936302557365426319781172245158144892491149682615365) (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((340167246045600186894283364828226936399069069903805853988863481210292679873076018725082381207991082936302557365426319781172245158144892491149682615365 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) * (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Int) = (1674190025889686537870582196440593232307621146358402552600855657028737305526902570261417422394588408143214243952270447853326745787995667681488031344639780178315189257 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogK : Rat) * L2.lo)) = N3.frac (1674190025889686537870582196440593232307621146358402552600855657028737305526902570261417422394588408143214243952270447853326745787995667681488031344639780178315189257) (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23279607312497597059294692243685771601803282484278385209175023456648953446304388007516887214737241406361629249192440729645252440 : Int) * 69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 + (289247502540823335438908050769810294946215247818715423989379588099478938363323031368043120098161441247009975881347774224257557373046875 : Int) * 156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801) * (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) = (340167246045619277229451059168365904330419877383272304195219516428275978925890584335014360528061373782229036020548622439580414111243693489936303709115 : Int) * 156532771876772605325202997309679161062877798502369645688045019380545488251807578659790361883960377304249003189218832102960239801 * 69311959956839003084371010311076288082287219244039591002684233604310803111147715387405562363338284697238223416254290100667459875809099527513190694912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) = N3.frac (340167246045619277229451059168365904330419877383272304195219516428275978925890584335014360528061373782229036020548622439580414111243693489936303709115) (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275816605016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((340167246045619277229451059168365904330419877383272304195219516428275978925890584335014360528061373782229036020548622439580414111243693489936303709115 : Int) * 1275816605016 + (1 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) * (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) = (340167246047412085592018970853433803845103205332653042179785264179564674329664261803499335896671366087582675400499476067682533001029104515892603837371 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 * 1275816605016 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) / q11EdgeS001G010082P00LogDown)) = N3.frac (340167246047412085592018970853433803845103205332653042179785264179564674329664261803499335896671366087582675400499476067682533001029104515892603837371) (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((340167246047412085592018970853433803845103205332653042179785264179564674329664261803499335896671366087582675400499476067682533001029104515892603837371 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096) * (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Int) = (1674190025890550518498743719965048418030736410349461962316676322120909264194068995249354142143093062248805486337683371225847197614261477299191933385984136986412966903 : Int) * 2287294678575687101784243340265517506715478235053306503088579708942256502667874607784383557990163395008861372736391573322026175901700284407935292932096 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) / q11EdgeS001G010082P00LogDown)) + ((q11EdgeS001G010082P00LogK : Rat) * L2.hi)) = N3.frac (1674190025890550518498743719965048418030736410349461962316676322120909264194068995249354142143093062248805486337683371225847197614261477299191933385984136986412966903) (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687766514499 : Int) * 1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 ≤ (1674190025889686537870582196440593232307621146358402552600855657028737305526902570261417422394588408143214243952270447853326745787995667681488031344639780178315189257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586052913294654094306573448097387465258892356678428857885452468374435448007673180150684137830564152765132900521465366603258913729009137065003204222153277149578002432 rfl
  have hInt114 : (1674190025889686537870582196440593232307621146358402552600855657028737305526902570261417422394588408143214243952270447853326745787995667681488031344639780178315189257 : Int) * 1099511627776 < ((1687766514499 : Int)+1) * 1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504614181210506762791168318005173296533995443086827310045426985733925082210391417829998024449596462683275880881309240731844205120602280899901243777846722850421997567 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogK : Rat) * L2.lo))) = N3.frac (1687766514499) 1099511627776 := root129_rdn_cert (1687766514499 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687766514501 : Int)-1) * 1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 < (1674190025890550518498743719965048418030736410349461962316676322120909264194068995249354142143093062248805486337683371225847197614261477299191933385984136986412966903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445342565626300953834669479981686243947694444276861745147504363704422261770512476530279553100871835392252654345408374616668079295531320165481761645488434871143497727 rfl
  have hInt118 : (1674190025890550518498743719965048418030736410349461962316676322120909264194068995249354142143093062248805486337683371225847197614261477299191933385984136986412966903 : Int) * 1099511627776 ≤ (1687766514501 : Int) * 1090667094505160857097741766102560761792887799765256167930879454108360530218064597980682162280160615448408781402774607335103118849611417964904448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 645324528878859903263072286120874517845193355488394422783375090403938268447552121450402609179288780056156127057366232718435039554080097799422686354511565128856502272 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) / q11EdgeS001G010082P00LogDown)) + ((q11EdgeS001G010082P00LogK : Rat) * L2.hi))) = N3.frac (1687766514501) 1099511627776 := root129_rup_cert (1687766514501 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G010082P00LogPositive.lo = N3.frac (1687766514499) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G010082P00LogPositive.hi = N3.frac (1687766514501) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687766514499 : Int) * 1099511627776 = (1687766514499 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogK : Rat) * L2.lo))) = q11EdgeS001G010082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687766514501 : Int) * 1099511627776 = (1687766514501 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P00LogY * q11EdgeS001G010082P00LogP6) / ((1 : Rat) - (q11EdgeS001G010082P00LogY ^ 2))))) + ((q11EdgeS001G010082P00LogUp - q11EdgeS001G010082P00LogDown) / q11EdgeS001G010082P00LogDown)) + ((q11EdgeS001G010082P00LogK : Rat) * L2.hi))) = q11EdgeS001G010082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G010082P00LogValue : QI := ⟨((1687766514499 : Rat) / 1099511627776), ((1687766514501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P00LogValue_exact : logI q11EdgeS001G010082P00LogArgument = q11EdgeS001G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P00LogArgument q11EdgeS001G010082P00LogK q11EdgeS001G010082P00LogPositive q11EdgeS001G010082P00LogValue q11EdgeS001G010082P00LogK_exact q11EdgeS001G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00LogArgument = N3.frac (454623500753757527057450001707862421311601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (454623500753757527057450001707862421311601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454623500753757527057450001707862421311600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P00LogPositive.lo = N3.frac (1687766514499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082P00LogPositive.hi = N3.frac (1687766514501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082P00LogValue.lo = N3.frac (1687766514499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082P00LogValue.hi = N3.frac (1687766514501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1687766514499 : Int) * 1099511627776 = (1687766514499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082P00LogPositive.lo = q11EdgeS001G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1687766514501 : Int) * 1099511627776 = (1687766514501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082P00LogPositive.hi = q11EdgeS001G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P00AtanMagnitude : Rat := ((673687187616270164199 : Rat) / 27732183387500000000)
def q11EdgeS001G010082P00AtanReduced : Rat := ((27732183387500000000 : Rat) / 673687187616270164199)
def q11EdgeS001G010082P00AtanRatio : Rat := ((27732183387500000000 : Rat) / 673687187616270164199)
def q11EdgeS001G010082P00AtanDown : Rat := ((22630575925 : Rat) / 549755813888)
def q11EdgeS001G010082P00AtanUp : Rat := ((45261151851 : Rat) / 1099511627776)
def q11EdgeS001G010082P00AtanIndex : Nat := 0
theorem q11EdgeS001G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P00AtanArgument = q11EdgeS001G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P00AtanArgument = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (673687187616270164199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673687187616270164199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P00AtanMagnitude = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673687187616270164199 : Int) * 27732183387500000000 = (673687187616270164199 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082P00AtanArgument = q11EdgeS001G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P00AtanMagnitude = q11EdgeS001G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P00AtanMagnitude = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (673687187616270164199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645955004228770164198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (673687187616270164199 : Int) = (27732183387500000000 : Int) * 1 * (673687187616270164199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P00AtanMagnitude) = N3.frac (27732183387500000000) (673687187616270164199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P00AtanReduced = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hInt14 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 673687187616270164199 = (27732183387500000000 : Int) * 673687187616270164199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P00AtanMagnitude) = q11EdgeS001G010082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P00AtanIndex_exact : atIdx q11EdgeS001G010082P00AtanReduced = q11EdgeS001G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P00AtanReduced = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (673687187616270164199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673687187616270164198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 673687187616270164199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451829720516270164198 rfl
  have hBridge13 : q11EdgeS001G010082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P00AtanIndex]
theorem q11EdgeS001G010082P00AtanRatio_exact : (q11EdgeS001G010082P00AtanReduced - (q11EdgeS001G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P00AtanReduced * ((q11EdgeS001G010082P00AtanIndex : Rat) / 4)) = q11EdgeS001G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P00AtanReduced = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 673687187616270164199) * (673687187616270164199 : Int) = (27732183387500000000 : Int) * 673687187616270164199 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P00AtanReduced - ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (673687187616270164199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 673687187616270164199 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P00AtanReduced * ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P00AtanReduced * ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (673687187616270164199 : Int) = (27732183387500000000 : Int) * 673687187616270164199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P00AtanReduced - ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P00AtanReduced * ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (673687187616270164199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P00AtanRatio = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hInt35 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (673687187616270164199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 673687187616270164199 = (27732183387500000000 : Int) * 673687187616270164199 := rfl
  have hBridge38 : ((q11EdgeS001G010082P00AtanReduced - ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P00AtanReduced * ((q11EdgeS001G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P00AtanDown_exact : rdn q11EdgeS001G010082P00AtanRatio = q11EdgeS001G010082P00AtanDown := by
  have hBridge1 : q11EdgeS001G010082P00AtanRatio = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hInt2 : 0 < (673687187616270164199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45261151850 : Int) * 673687187616270164199 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73227338764627381850 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((45261151850 : Int)+1) * 673687187616270164199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600459848851642782348 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P00AtanRatio) = N3.frac (45261151850) 1099511627776 := root129_rdn_cert (45261151850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45261151850 : Int) * 549755813888 = (22630575925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P00AtanRatio) = q11EdgeS001G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P00AtanUp_exact : rup q11EdgeS001G010082P00AtanRatio = q11EdgeS001G010082P00AtanUp := by
  have hBridge1 : q11EdgeS001G010082P00AtanRatio = N3.frac (27732183387500000000) (673687187616270164199) := rfl
  have hInt2 : 0 < (673687187616270164199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45261151851 : Int)-1) * 673687187616270164199 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73227338764627381849 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (45261151851 : Int) * 673687187616270164199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 600459848851642782349 rfl
  have hBridge5 : (rup q11EdgeS001G010082P00AtanRatio) = N3.frac (45261151851) 1099511627776 := root129_rup_cert (45261151851 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P00AtanUp = N3.frac (45261151851) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45261151851 : Int) * 1099511627776 = (45261151851 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P00AtanRatio) = q11EdgeS001G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P00AtanH0 : Rat := ((1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G010082P00AtanH1 : Rat := ((1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G010082P00AtanH2 : Rat := ((19108514700664992024322334651533359362527712769403354049498486611770426637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G010082P00AtanH3 : Rat := ((9031139405307662409700797399023737095471258049039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G010082P00AtanH4 : Rat := ((3319936717239955523991359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P00AtanP1 : Rat := ((512142966697189605625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G010082P00AtanP2 : Rat := ((262290418337398661464388913691543031640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G010082P00AtanP3 : Rat := ((134330192983562292526669282610265049059290582720994240478515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G010082P00AtanP4 : Rat := ((68796263551607596010107977331402806209212949020966419397110665391956469879150390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G010082P00AtanP5 : Rat := ((35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G010082P00AtanP6 : Rat := ((18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G010082P00AtanH6_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 6 0 = q11EdgeS001G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P00AtanH5_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 5 1 = q11EdgeS001G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-512142966697189605625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH6)) = q11EdgeS001G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 5 0 q11EdgeS001G010082P00AtanH6 q11EdgeS001G010082P00AtanH5 q11EdgeS001G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_95fe6554769f3611 : q11EdgeS001G010082P00AtanH4 = N3.frac (3319936717239955523991359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanH4_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 4 2 = q11EdgeS001G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH4 = N3.frac (3319936717239955523991359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95fe6554769f3611
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-512142966697189605625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-512142966697189605625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH5) = N3.frac (-512142966697189605625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-512142966697189605625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319936717239955523991359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH5)) = N3.frac (3319936717239955523991359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319936717239955523991359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319936717239955523991359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH5)) = q11EdgeS001G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 4 1 q11EdgeS001G010082P00AtanH5 q11EdgeS001G010082P00AtanH4 q11EdgeS001G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d53f191feeeaf17 : q11EdgeS001G010082P00AtanH3 = N3.frac (9031139405307662409700797399023737095471258049039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanH3_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 3 3 = q11EdgeS001G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH3 = N3.frac (9031139405307662409700797399023737095471258049039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d53f191feeeaf17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH4 = N3.frac (3319936717239955523991359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_95fe6554769f3611
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-512142966697189605625 : Int) * (3319936717239955523991359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1700282239614199526357500486894869807117794375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH4) = N3.frac (-1700282239614199526357500486894869807117794375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1700282239614199526357500486894869807117794375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031139405307662409700797399023737095471258049039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH4)) = N3.frac (9031139405307662409700797399023737095471258049039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031139405307662409700797399023737095471258049039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031139405307662409700797399023737095471258049039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH4)) = q11EdgeS001G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 3 2 q11EdgeS001G010082P00AtanH4 q11EdgeS001G010082P00AtanH3 q11EdgeS001G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7da7b75f182b8ca9 : q11EdgeS001G010082P00AtanH2 = N3.frac (19108514700664992024322334651533359362527712769403354049498486611770426637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanH2_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 2 4 = q11EdgeS001G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH2 = N3.frac (19108514700664992024322334651533359362527712769403354049498486611770426637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7da7b75f182b8ca9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH3 = N3.frac (9031139405307662409700797399023737095471258049039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d53f191feeeaf17
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-512142966697189605625 : Int) * (9031139405307662409700797399023737095471258049039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4625234527690158889361719739711038333352260290591496282406107320244375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH3) = N3.frac (-4625234527690158889361719739711038333352260290591496282406107320244375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4625234527690158889361719739711038333352260290591496282406107320244375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19108514700664992024322334651533359362527712769403354049498486611770426637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH3)) = N3.frac (19108514700664992024322334651533359362527712769403354049498486611770426637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19108514700664992024322334651533359362527712769403354049498486611770426637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19108514700664992024322334651533359362527712769403354049498486611770426637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH3)) = q11EdgeS001G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 2 3 q11EdgeS001G010082P00AtanH3 q11EdgeS001G010082P00AtanH2 q11EdgeS001G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43fea836483bc84b : q11EdgeS001G010082P00AtanH1 = N3.frac (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanH1_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 1 5 = q11EdgeS001G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH1 = N3.frac (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43fea836483bc84b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH2 = N3.frac (19108514700664992024322334651533359362527712769403354049498486611770426637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7da7b75f182b8ca9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-512142966697189605625 : Int) * (19108514700664992024322334651533359362527712769403354049498486611770426637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1957258281595085803187785064632386003090125338082081052418373344437098683770630314417605006625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH2) = N3.frac (-1957258281595085803187785064632386003090125338082081052418373344437098683770630314417605006625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1957258281595085803187785064632386003090125338082081052418373344437098683770630314417605006625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH2)) = N3.frac (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH2)) = q11EdgeS001G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 1 4 q11EdgeS001G010082P00AtanH2 q11EdgeS001G010082P00AtanH1 q11EdgeS001G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d65ee6e37074f7d4 : q11EdgeS001G010082P00AtanH0 = N3.frac (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanH0_exact : hsum (-q11EdgeS001G010082P00AtanDown ^ 2) 0 6 = q11EdgeS001G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge8 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (-512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P00AtanH0 = N3.frac (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d65ee6e37074f7d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P00AtanH1 = N3.frac (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_43fea836483bc84b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-512142966697189605625 : Int) * (1925437293662663621357945082611799404907944033507178816829482452463893982001104240995364590627551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-986099167765804417926898704235502032933117886361749131693863644361513655757756196121705527789442966848977852949574375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH1) = N3.frac (-986099167765804417926898704235502032933117886361749131693863644361513655757756196121705527789442966848977852949574375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-986099167765804417926898704235502032933117886361749131693863644361513655757756196121705527789442966848977852949574375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH1)) = N3.frac (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P00AtanDown ^ 2)) * q11EdgeS001G010082P00AtanH1)) = q11EdgeS001G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P00AtanDown ^ 2) 0 5 q11EdgeS001G010082P00AtanH1 q11EdgeS001G010082P00AtanH0 q11EdgeS001G010082P00AtanH1_exact hBridge33
theorem q11EdgeS001G010082P00AtanP0_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cc574194b3858cb : q11EdgeS001G010082P00AtanP1 = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP1_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP1 = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cc574194b3858cb
  have hBridge2 : q11EdgeS001G010082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP0 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512142966697189605625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (512142966697189605625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP0 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 0 q11EdgeS001G010082P00AtanP0 q11EdgeS001G010082P00AtanP1 q11EdgeS001G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_366ac57c66cf2f7c : q11EdgeS001G010082P00AtanP2 = N3.frac (262290418337398661464388913691543031640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP2_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP2 = N3.frac (262290418337398661464388913691543031640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366ac57c66cf2f7c
  have hBridge2 : q11EdgeS001G010082P00AtanP1 = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cc574194b3858cb
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512142966697189605625 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (262290418337398661464388913691543031640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP1 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (262290418337398661464388913691543031640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262290418337398661464388913691543031640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (262290418337398661464388913691543031640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP1 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 1 q11EdgeS001G010082P00AtanP1 q11EdgeS001G010082P00AtanP2 q11EdgeS001G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aea0ddc27a9ae0ed : q11EdgeS001G010082P00AtanP3 = N3.frac (134330192983562292526669282610265049059290582720994240478515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP3_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP3 = N3.frac (134330192983562292526669282610265049059290582720994240478515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aea0ddc27a9ae0ed
  have hBridge2 : q11EdgeS001G010082P00AtanP2 = N3.frac (262290418337398661464388913691543031640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366ac57c66cf2f7c
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262290418337398661464388913691543031640625 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (134330192983562292526669282610265049059290582720994240478515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP2 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (134330192983562292526669282610265049059290582720994240478515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134330192983562292526669282610265049059290582720994240478515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (134330192983562292526669282610265049059290582720994240478515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP2 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 2 q11EdgeS001G010082P00AtanP2 q11EdgeS001G010082P00AtanP3 q11EdgeS001G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fb3a90c8ec9df0a : q11EdgeS001G010082P00AtanP4 = N3.frac (68796263551607596010107977331402806209212949020966419397110665391956469879150390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP4_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP4 = N3.frac (68796263551607596010107977331402806209212949020966419397110665391956469879150390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3fb3a90c8ec9df0a
  have hBridge2 : q11EdgeS001G010082P00AtanP3 = N3.frac (134330192983562292526669282610265049059290582720994240478515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aea0ddc27a9ae0ed
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134330192983562292526669282610265049059290582720994240478515625 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (68796263551607596010107977331402806209212949020966419397110665391956469879150390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP3 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (68796263551607596010107977331402806209212949020966419397110665391956469879150390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68796263551607596010107977331402806209212949020966419397110665391956469879150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (68796263551607596010107977331402806209212949020966419397110665391956469879150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP3 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 3 q11EdgeS001G010082P00AtanP3 q11EdgeS001G010082P00AtanP4 q11EdgeS001G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2df9cda5d4f9cf92 : q11EdgeS001G010082P00AtanP5 = N3.frac (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP5_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP5 = N3.frac (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2df9cda5d4f9cf92
  have hBridge2 : q11EdgeS001G010082P00AtanP4 = N3.frac (68796263551607596010107977331402806209212949020966419397110665391956469879150390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3fb3a90c8ec9df0a
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68796263551607596010107977331402806209212949020966419397110665391956469879150390625 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP4 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP4 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 4 q11EdgeS001G010082P00AtanP4 q11EdgeS001G010082P00AtanP5 q11EdgeS001G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc498a634c3bdc1c : q11EdgeS001G010082P00AtanP6 = N3.frac (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanP6_exact : (q11EdgeS001G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P00AtanP6 = N3.frac (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc498a634c3bdc1c
  have hBridge2 : q11EdgeS001G010082P00AtanP5 = N3.frac (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2df9cda5d4f9cf92
  have hBridge3 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22630575925 : Int) * (22630575925 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (512142966697189605625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P00AtanDown ^ 2) = (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanDown) := pow_two q11EdgeS001G010082P00AtanDown
  have hBridge10 : (q11EdgeS001G010082P00AtanDown ^ 2) = N3.frac (512142966697189605625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35233522513002048142765327187806902342056698626224015386006995799910074095897209896958145999908447265625 : Int) * (512142966697189605625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P00AtanP5 * (q11EdgeS001G010082P00AtanDown ^ 2)) = N3.frac (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P00AtanP5 * (q11EdgeS001G010082P00AtanDown ^ 2)) = q11EdgeS001G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P00AtanDown ^ 2) 5 q11EdgeS001G010082P00AtanP5 q11EdgeS001G010082P00AtanP6 q11EdgeS001G010082P00AtanP5_exact hBridge19
def q11EdgeS001G010082P00AtanSeries : QI := ⟨((155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Rat) / (9009 * 2 ^ 507)), ((155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G010082P00AtanShifted : QI := ⟨((155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Rat) / (9009 * 2 ^ 507)), ((155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G010082P00AtanPositive : QI := ⟨((550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Rat) / (859165191650390625 * 2 ^ 507)), ((550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G010082P00AtanValue : QI := ⟨((210234151745 : Rat) / 137438953472), ((840936606981 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ad1e4fd76d58d19d : q11EdgeS001G010082P00AtanSeries.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8a1af43edb99705 : q11EdgeS001G010082P00AtanSeries.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanSeries_exact : atser q11EdgeS001G010082P00AtanRatio = q11EdgeS001G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P00AtanRatio q11EdgeS001G010082P00AtanDown q11EdgeS001G010082P00AtanUp q11EdgeS001G010082P00AtanH0 q11EdgeS001G010082P00AtanP6 q11EdgeS001G010082P00AtanSeries
    q11EdgeS001G010082P00AtanDown_exact q11EdgeS001G010082P00AtanUp_exact q11EdgeS001G010082P00AtanH0_exact q11EdgeS001G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00AtanDown = N3.frac (22630575925) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P00AtanUp = N3.frac (45261151851) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P00AtanH0 = N3.frac (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d65ee6e37074f7d4
  have hBridge7 : q11EdgeS001G010082P00AtanP6 = N3.frac (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bc498a634c3bdc1c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (22630575925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22630575925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (22630575925 : Int) * (1746571679654722137605073087817334057449963478237321741485148845420744738353686528841323831408866335534206586773138328857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (39525923004880967119849904179024370918209710382726794839332883206220252371357362494593281244210249324483387596604607701725956967725 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) = N3.frac (39525923004880967119849904179024370918209710382726794839332883206220252371357362494593281244210249324483387596604607701725956967725) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22630575925 : Int) * (18044600747001088165530082987395688159724448727113891186825858295589637425982901477135803468852244607879118978977203369140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) = N3.frac (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat)) = N3.frac (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((39525923004880967119849904179024370918209710382726794839332883206220252371357362494593281244210249324483387596604607701725956967725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) - ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat))) = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((39525923004880967119849904179024370918209710382726794839332883206220252371357362494593281244210249324483387596604607701725956967725 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (408359707241319841787647510917808938916267663997720520625650945911632382411927619630116451937739094205280255275852079689502716064453125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (155297703810276461511809277187545285317593282774942277386996124904228712206722934603366261410906878475952112626538383432568464544762609297964902322234066825 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) + ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat))) = N3.frac (155297703810276461511809277187545285317593282774942277386996124904228712206722934603366261410906878475952112626538383432568464544762609297964902322234066825) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45261151851 : Int) * 549755813888 - (22630575925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G010082P00AtanUp - q11EdgeS001G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((155297703810276461511809277187545285317593282774942277386996124904228712206722934603366261410906878475952112626538383432568464544762609297964902322234066825 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) + ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P00AtanUp - q11EdgeS001G010082P00AtanDown)) = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P00AtanSeries.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1e4fd76d58d19d
  have hBridge52 : q11EdgeS001G010082P00AtanSeries.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a1af43edb99705
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) - ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat))) = q11EdgeS001G010082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanH0) + ((q11EdgeS001G010082P00AtanDown * q11EdgeS001G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P00AtanUp - q11EdgeS001G010082P00AtanDown)) = q11EdgeS001G010082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_42348f29ff7da03c : q11EdgeS001G010082P00AtanShifted.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6c6334f72a992b3 : q11EdgeS001G010082P00AtanShifted.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanShifted_exact : atanS q11EdgeS001G010082P00AtanReduced = q11EdgeS001G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P00AtanReduced q11EdgeS001G010082P00AtanRatio q11EdgeS001G010082P00AtanIndex q11EdgeS001G010082P00AtanSeries q11EdgeS001G010082P00AtanShifted
    q11EdgeS001G010082P00AtanIndex_exact q11EdgeS001G010082P00AtanRatio_exact q11EdgeS001G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00AtanSeries.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad1e4fd76d58d19d
  have hBridge5 : q11EdgeS001G010082P00AtanSeries.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a1af43edb99705
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P00AtanSeries.lo) = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P00AtanSeries.hi) = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P00AtanShifted.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42348f29ff7da03c
  have hBridge17 : q11EdgeS001G010082P00AtanShifted.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6c6334f72a992b3
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P00AtanSeries.lo) = q11EdgeS001G010082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P00AtanSeries.hi) = q11EdgeS001G010082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35b88243b0c70ce6 : q11EdgeS001G010082P00AtanPositive.lo = N3.frac (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edd2db2429f76dc5 : q11EdgeS001G010082P00AtanPositive.hi = N3.frac (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P00AtanPositive_exact : atanP q11EdgeS001G010082P00AtanMagnitude = q11EdgeS001G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P00AtanMagnitude q11EdgeS001G010082P00AtanReduced q11EdgeS001G010082P00AtanShifted q11EdgeS001G010082P00AtanPositive
    q11EdgeS001G010082P00AtanReduced_exact q11EdgeS001G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00AtanMagnitude = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (673687187616270164199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645955004228770164198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P00AtanShifted.lo = N3.frac (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42348f29ff7da03c
  have hBridge24 : q11EdgeS001G010082P00AtanShifted.hi = N3.frac (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b6c6334f72a992b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (155297703813709546556950484952745091157828467741798859499699826698429169366057037874243613519264280536804041235935219470467970436567429953835838377205303177 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P00AtanShifted.hi) = N3.frac (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (155297703810276460945822722951075984599913832642859088049049142603388070619570723569843779387975197668610710240831998864050030732431626848314137856902035575 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P00AtanShifted.lo) = N3.frac (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P00AtanPositive.lo = N3.frac (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35b88243b0c70ce6
  have hBridge46 : q11EdgeS001G010082P00AtanPositive.hi = N3.frac (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edd2db2429f76dc5
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P00AtanShifted.hi) = q11EdgeS001G010082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P00AtanShifted.lo) = q11EdgeS001G010082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P00AtanValue_exact : atanI q11EdgeS001G010082P00AtanArgument = q11EdgeS001G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P00AtanArgument q11EdgeS001G010082P00AtanMagnitude q11EdgeS001G010082P00AtanPositive q11EdgeS001G010082P00AtanValue
    q11EdgeS001G010082P00AtanMagnitude_exact q11EdgeS001G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00AtanArgument = N3.frac (673687187616270164199) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (673687187616270164199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673687187616270164199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P00AtanPositive.lo = N3.frac (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35b88243b0c70ce6
  have hBridge10 : q11EdgeS001G010082P00AtanPositive.hi = N3.frac (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edd2db2429f76dc5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681873213960 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 264543291144718903826772533858847566190603929463667069731024716975143726446126421869457885684578868508316763718519851327435124744253190312479802390703185742201263275114496 rfl
  have hInt13 : (550652864329545752288449238184051219350443490278699335033375973599411089144251497763973189267340362686518213865233914632659026023971937796629212117130291225789274163382471 : Int) * 1099511627776 < ((1681873213960 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95441767284679803533442627014197364990056815077372611524529139655447940690222614567839236651408320844372910809131377673078037660799074165272110512772014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P00AtanPositive.lo) = N3.frac (1681873213960) 1099511627776 := root129_rdn_cert (1681873213960 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681873213962 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 264543352471749401176509094305694493926106851606547524847365606127626491836495306092562367062769176994771964995693175665739583658559013988942114202142527210190240871350271 rfl
  have hInt17 : (550652864329873156847584803620705535824057408938416939626513267428226011475784691003463106882205408160547477777685870977220816119493018181889203287003077916105584997431097 : Int) * 1099511627776 ≤ (1681873213962 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95441705957649306183706066567350437254553892934492156408188250502965175299853730344734755273218012357917709531958053334773578746493250488809798701332672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G010082P00AtanPositive.hi) = N3.frac (1681873213962) 1099511627776 := root129_rup_cert (1681873213962 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P00AtanValue.lo = N3.frac (210234151745) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G010082P00AtanValue.hi = N3.frac (840936606981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681873213960 : Int) * 137438953472 = (210234151745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P00AtanPositive.lo) = q11EdgeS001G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681873213962 : Int) * 549755813888 = (840936606981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P00AtanPositive.hi) = q11EdgeS001G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P00 : EV := ⟨⟨((-401226392145 : Rat) / 1099511627776), ((-401226392141 : Rat) / 1099511627776)⟩, ⟨((1687766514499 : Rat) / 2199023255552), ((1687766514501 : Rat) / 2199023255552)⟩, ⟨((210234151745 : Rat) / 137438953472), ((840936606981 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082P00AtU_exact : edge q11EdgeS001G010082P00U q11EdgeS001G010082Y = q11EdgeS001G010082P00 := by
  refine q11Edge082_exact q11EdgeS001G010082P00U q11EdgeS001G010082Y q11EdgeS001G010082P00LogArgument q11EdgeS001G010082P00AtanArgument q11EdgeS001G010082P00LogValue q11EdgeS001G010082P00AtanValue q11EdgeS001G010082P00
    q11EdgeS001G010082P00LogArgument_exact q11EdgeS001G010082P00AtanArgument_exact q11EdgeS001G010082P00LogValue_exact q11EdgeS001G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P00U = N3.frac (673687187616270164199) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (673687187616270164199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673687187616270164199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P00LogValue.lo = N3.frac (1687766514499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082P00LogValue.hi = N3.frac (1687766514501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1687766514499 : Int) * (2199023255552 : Int) = (1687766514499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) = N3.frac (1687766514499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1687766514501 : Int) * (2199023255552 : Int) = (1687766514501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) = N3.frac (1687766514501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P00AtanValue.lo = N3.frac (210234151745) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G010082P00AtanValue.hi = N3.frac (840936606981) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1687766514499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511256741053 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-511256741053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673687187616270164199 : Int) * (-511256741053 : Int) * (688226760862005409793976565760000 : Int) = (-344427116029855263667577934161547 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-344427116029855263667577934161547) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (210234151745 : Int) * (268838578461720863200772096 : Int) = (36439075315674019601171875 : Int) * 62593859262233801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.lo) = N3.frac (36439075315674019601171875) (268838578461720863200772096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-344427116029855263667577934161547 : Int) * 268838578461720863200772096 + (36439075315674019601171875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-251143083221729773488577934161547 : Int) * 688226760862005409793976565760000 * 268838578461720863200772096 := rfl
  have hBridge57 : ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.lo)) = N3.frac (-251143083221729773488577934161547) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1687766514501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-511256741051 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-511256741051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673687187616270164199 : Int) * (-511256741051 : Int) * (688226760862005409793976565760000 : Int) = (-344427116028507889292345393833149 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-344427116028507889292345393833149) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (840936606981 : Int) * (1075354313846883452803088384 : Int) = (145756301262869404550859375 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.hi) = N3.frac (145756301262869404550859375) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-344427116028507889292345393833149 : Int) * 1075354313846883452803088384 + (145756301262869404550859375 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-251143083220271470379795393833149 : Int) * 688226760862005409793976565760000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.hi)) = N3.frac (-251143083220271470379795393833149) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-401226392145 : Int) * 688226760862005409793976565760000 ≤ (-251143083221729773488577934161547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494583198279370699164240238870528 rfl
  have hInt80 : (-251143083221729773488577934161547 : Int) * 1099511627776 < ((-401226392145 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193643562582634710629736326889471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.lo))) = N3.frac (-401226392145) 1099511627776 := root129_rdn_cert (-401226392145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-401226392141 : Int)-1) * 688226760862005409793976565760000 < (-251143083220271470379795393833149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33324140621646587867561119973375 rfl
  have hInt84 : (-251143083220271470379795393833149 : Int) * 1099511627776 ≤ (-401226392141 : Int) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654902620240358821926415445786624 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.hi))) = N3.frac (-401226392141) 1099511627776 := root129_rup_cert (-401226392141 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P00.g.lo = N3.frac (-401226392145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-401226392145 : Int) * 1099511627776 = (-401226392145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.lo))) = q11EdgeS001G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P00.g.hi = N3.frac (-401226392141) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-401226392141 : Int) * 1099511627776 = (-401226392141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P00AtanValue.hi))) = q11EdgeS001G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P00.l.lo = N3.frac (1687766514499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1687766514499 : Int) * 2199023255552 = (1687766514499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.lo) = q11EdgeS001G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P00.l.hi = N3.frac (1687766514501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1687766514501 : Int) * 2199023255552 = (1687766514501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P00LogValue.hi) = q11EdgeS001G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P00.a.lo = N3.frac (210234151745) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210234151745 : Int) * 137438953472 = (210234151745 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G010082P00AtanValue.lo = q11EdgeS001G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P00.a.hi = N3.frac (840936606981) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (840936606981 : Int) * 549755813888 = (840936606981 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082P00AtanValue.hi = q11EdgeS001G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P00_exact : edge (q11EdgeS001G010082X - pinnedEdge 0) q11EdgeS001G010082Y = q11EdgeS001G010082P00 := by
  rw [q11EdgeS001G010082P00U_exact]
  exact q11EdgeS001G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
