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
def q11EdgeS001G010082P02U : Rat := ((595444863538477912949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082P02LogArgument : Rat := ((355323659509794514474001174707910821876601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082P02AtanArgument : Rat := ((595444863538477912949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082P02U_exact : q11EdgeS001G010082X - pinnedEdge 2 = q11EdgeS001G010082P02U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (16 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (595444863538477912949 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 2) = N3.frac (595444863538477912949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P02U = N3.frac (595444863538477912949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595444863538477912949 : Int) * 312969296311169005000 = (595444863538477912949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 2) = q11EdgeS001G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P02LogArgument_exact : q11EdgeS001G010082P02U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P02LogArgument := by
  have hBridge1 : q11EdgeS001G010082P02U = N3.frac (595444863538477912949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595444863538477912949 : Int) * (595444863538477912949 : Int) * (97949780433508304960567109672690025000000 : Int) = (354554585514356583498844924707910821876601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082P02U * q11EdgeS001G010082P02U) = N3.frac (354554585514356583498844924707910821876601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02U ^ 2) = (q11EdgeS001G010082P02U * q11EdgeS001G010082P02U) := pow_two q11EdgeS001G010082P02U
  have hBridge8 : (q11EdgeS001G010082P02U ^ 2) = N3.frac (354554585514356583498844924707910821876601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354554585514356583498844924707910821876601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P02U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P02LogArgument = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 = (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P02U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P02AtanArgument_exact : q11EdgeS001G010082P02U / q11EdgeS001G010082Y = q11EdgeS001G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P02U = N3.frac (595444863538477912949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595444863538477912949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (595444863538477912949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P02U / q11EdgeS001G010082Y) = N3.frac (595444863538477912949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P02AtanArgument = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595444863538477912949 : Int) * 27732183387500000000 = (595444863538477912949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P02U / q11EdgeS001G010082Y) = q11EdgeS001G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P02LogK : Int := 2
def q11EdgeS001G010082P02LogDown : Rat := ((997150002597 : Rat) / 1099511627776)
def q11EdgeS001G010082P02LogUp : Rat := ((498575001299 : Rat) / 549755813888)
def q11EdgeS001G010082P02LogY : Rat := ((-102361625179 : Rat) / 2096661630373)
theorem q11EdgeS001G010082P02LogK_exact : logRed q11EdgeS001G010082P02LogArgument = q11EdgeS001G010082P02LogK := by
  have hBridge1 : q11EdgeS001G010082P02LogArgument = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (39410541854798181315057385627794959683401 : Int) * 355323659509794514474001174707910821876601 + (-142966098475502686422522597504751033579826 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P02LogArgument.num = (355323659509794514474001174707910821876601 : Int) ∧ q11EdgeS001G010082P02LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (39410541854798181315057385627794959683401) (-142966098475502686422522597504751033579826) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355323659509794514474001174707910821876601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355323659509794514474001174707910821876601 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355323659509794514474001174707910821876601 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (355323659509794514474001174707910821876601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P02LogArgument / pow2z (2 : Int)) = N3.frac (355323659509794514474001174707910821876601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (355323659509794514474001174707910821876601 : Int) * 3 ≤ (4 : Int) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501225508406749335947070230639307934370197 rfl
  have hBridge42 : (q11EdgeS001G010082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391799121734033219842268438690760100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391799121734033219842268438690760099999999 rfl
  have hInt45 : (2 : Int) * 391799121734033219842268438690760100000000 ≤ (355323659509794514474001174707910821876601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282372735061317103737466646742212265629803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355323659509794514474001174707910821876601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G010082P02LogDown_exact : rdn (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK) = q11EdgeS001G010082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogArgument = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355323659509794514474001174707910821876601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK) = N3.frac (355323659509794514474001174707910821876601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997150002597 : Int) * 391799121734033219842268438690760100000000 ≤ (355323659509794514474001174707910821876601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345804515582378463968620110883576816069376 rfl
  have hInt18 : (355323659509794514474001174707910821876601 : Int) * 1099511627776 < ((997150002597 : Int)+1) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45994606151654755873648327807183283930623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK)) = N3.frac (997150002597) 1099511627776 := root129_rdn_cert (997150002597 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P02LogDown = N3.frac (997150002597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997150002597 : Int) * 1099511627776 = (997150002597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK)) = q11EdgeS001G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P02LogUp_exact : rup (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK) = q11EdgeS001G010082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogArgument = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355323659509794514474001174707910821876601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (355323659509794514474001174707910821876601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK) = N3.frac (355323659509794514474001174707910821876601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997150002598 : Int)-1) * 391799121734033219842268438690760100000000 < (355323659509794514474001174707910821876601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345804515582378463968620110883576816069375 rfl
  have hInt18 : (355323659509794514474001174707910821876601 : Int) * 1099511627776 ≤ (997150002598 : Int) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45994606151654755873648327807183283930624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK)) = N3.frac (997150002598) 1099511627776 := root129_rup_cert (997150002598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P02LogUp = N3.frac (498575001299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997150002598 : Int) * 549755813888 = (498575001299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P02LogArgument / pow2z q11EdgeS001G010082P02LogK)) = q11EdgeS001G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P02LogY_exact : logCoordinate q11EdgeS001G010082P02LogDown = q11EdgeS001G010082P02LogY := by
  have hBridge1 : q11EdgeS001G010082P02LogDown = N3.frac (997150002597) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((997150002597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102361625179 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P02LogDown - (1 : Rat)) = N3.frac (-102361625179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((997150002597 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096661630373 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P02LogDown + (1 : Rat)) = N3.frac (2096661630373) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102361625179 : Int) * 1099511627776 * (2096661630373 : Int) = (-102361625179 : Int) * 1099511627776 * (2096661630373 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P02LogDown - (1 : Rat)) / (q11EdgeS001G010082P02LogDown + (1 : Rat))) = N3.frac (-102361625179) (2096661630373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P02LogDown = ((q11EdgeS001G010082P02LogDown - (1 : Rat)) / (q11EdgeS001G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P02LogDown = N3.frac (-102361625179) (2096661630373) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt23 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102361625179 : Int) * 2096661630373 = (-102361625179 : Int) * 2096661630373 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P02LogDown = q11EdgeS001G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P02LogH0 : Rat := ((517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132 : Rat) / 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435)
def q11EdgeS001G010082P02LogH1 : Rat := ((39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017 : Rat) / 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515)
def q11EdgeS001G010082P02LogH2 : Rat := ((5361061231742524786366723498084072392772157965343113762733335689288208915232 : Rat) / 26759662947732769499581927111034680225406692788098859175589982185018364862035)
def q11EdgeS001G010082P02LogH3 : Rat := ((174245606162611143057925824276724399706032898159965 : Rat) / 1217457864769327810671009495940077809798738982274383)
def q11EdgeS001G010082P02LogH4 : Rat := ((4404562821440509638031708 : Rat) / 39563909930505298285072161)
def q11EdgeS001G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P02LogP1 : Rat := ((10477902309286086782041 : Rat) / 4395989992278366476119129)
def q11EdgeS001G010082P02LogP2 : Rat := ((109786436802942710189325392912196574640125681 : Rat) / 19324728012211552550333484062540917615852999718641)
def q11EdgeS001G010082P02LogP3 : Rat := ((1150331559705844449504151853544380087210561984699713852713093694921 : Rat) / 84951310945183395236768022574713270556846643771742410081238038682597983689)
def q11EdgeS001G010082P02LogP4 : Rat := ((12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761 : Rat) / 373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881)
def q11EdgeS001G010082P02LogP5 : Rat := ((126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201 : Rat) / 1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649)
def q11EdgeS001G010082P02LogP6 : Rat := ((1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241 : Rat) / 7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721)
theorem q11EdgeS001G010082P02LogH6_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 6 0 = q11EdgeS001G010082P02LogH6 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P02LogH5_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 5 1 = q11EdgeS001G010082P02LogH5 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4395989992278366476119129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH6)) = q11EdgeS001G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 5 0 q11EdgeS001G010082P02LogH6 q11EdgeS001G010082P02LogH5 q11EdgeS001G010082P02LogH6_exact hBridge32
theorem q11EdgeS001G010082P02LogH4_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 4 2 = q11EdgeS001G010082P02LogH4 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH4 = N3.frac (4404562821440509638031708) (39563909930505298285072161) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (1 : Int) * (4395989992278366476119129 : Int) = (952536573571462434731 : Int) * 4395989992278366476119129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH5) = N3.frac (952536573571462434731) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39563909930505298285072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4395989992278366476119129 + (952536573571462434731 : Int) * 9) * (39563909930505298285072161 : Int) = (4404562821440509638031708 : Int) * 9 * 4395989992278366476119129 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH5)) = N3.frac (4404562821440509638031708) (39563909930505298285072161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39563909930505298285072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39563909930505298285072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4404562821440509638031708 : Int) * 39563909930505298285072161 = (4404562821440509638031708 : Int) * 39563909930505298285072161 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH5)) = q11EdgeS001G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 4 1 q11EdgeS001G010082P02LogH5 q11EdgeS001G010082P02LogH4 q11EdgeS001G010082P02LogH5_exact hBridge32
theorem q11EdgeS001G010082P02LogH3_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 3 3 = q11EdgeS001G010082P02LogH3 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH3 = N3.frac (174245606162611143057925824276724399706032898159965) (1217457864769327810671009495940077809798738982274383) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH4 = N3.frac (4404562821440509638031708) (39563909930505298285072161) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39563909930505298285072161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173922552109903972953001356562868258542676997467769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (4404562821440509638031708 : Int) * (173922552109903972953001356562868258542676997467769 : Int) = (46150578958167157846352530550877309050842956028 : Int) * 4395989992278366476119129 * 39563909930505298285072161 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH4) = N3.frac (46150578958167157846352530550877309050842956028) (173922552109903972953001356562868258542676997467769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173922552109903972953001356562868258542676997467769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1217457864769327810671009495940077809798738982274383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173922552109903972953001356562868258542676997467769 + (46150578958167157846352530550877309050842956028 : Int) * 7) * (1217457864769327810671009495940077809798738982274383 : Int) = (174245606162611143057925824276724399706032898159965 : Int) * 7 * 173922552109903972953001356562868258542676997467769 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH4)) = N3.frac (174245606162611143057925824276724399706032898159965) (1217457864769327810671009495940077809798738982274383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1217457864769327810671009495940077809798738982274383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1217457864769327810671009495940077809798738982274383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174245606162611143057925824276724399706032898159965 : Int) * 1217457864769327810671009495940077809798738982274383 = (174245606162611143057925824276724399706032898159965 : Int) * 1217457864769327810671009495940077809798738982274383 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH4)) = q11EdgeS001G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 3 2 q11EdgeS001G010082P02LogH4 q11EdgeS001G010082P02LogH3 q11EdgeS001G010082P02LogH4_exact hBridge32
theorem q11EdgeS001G010082P02LogH2_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 2 4 = q11EdgeS001G010082P02LogH2 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH2 = N3.frac (5361061231742524786366723498084072392772157965343113762733335689288208915232) (26759662947732769499581927111034680225406692788098859175589982185018364862035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH3 = N3.frac (174245606162611143057925824276724399706032898159965) (1217457864769327810671009495940077809798738982274383) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1217457864769327810671009495940077809798738982274383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5351932589546553899916385422206936045081338557619771835117996437003672972407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (174245606162611143057925824276724399706032898159965 : Int) * (5351932589546553899916385422206936045081338557619771835117996437003672972407 : Int) = (1825728439194177290067615175427269538163881544668385523067850456907188565 : Int) * 4395989992278366476119129 * 1217457864769327810671009495940077809798738982274383 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH3) = N3.frac (1825728439194177290067615175427269538163881544668385523067850456907188565) (5351932589546553899916385422206936045081338557619771835117996437003672972407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5351932589546553899916385422206936045081338557619771835117996437003672972407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26759662947732769499581927111034680225406692788098859175589982185018364862035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5351932589546553899916385422206936045081338557619771835117996437003672972407 + (1825728439194177290067615175427269538163881544668385523067850456907188565 : Int) * 5) * (26759662947732769499581927111034680225406692788098859175589982185018364862035 : Int) = (5361061231742524786366723498084072392772157965343113762733335689288208915232 : Int) * 5 * 5351932589546553899916385422206936045081338557619771835117996437003672972407 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH3)) = N3.frac (5361061231742524786366723498084072392772157965343113762733335689288208915232) (26759662947732769499581927111034680225406692788098859175589982185018364862035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26759662947732769499581927111034680225406692788098859175589982185018364862035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26759662947732769499581927111034680225406692788098859175589982185018364862035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5361061231742524786366723498084072392772157965343113762733335689288208915232 : Int) * 26759662947732769499581927111034680225406692788098859175589982185018364862035 = (5361061231742524786366723498084072392772157965343113762733335689288208915232 : Int) * 26759662947732769499581927111034680225406692788098859175589982185018364862035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH3)) = q11EdgeS001G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 2 3 q11EdgeS001G010082P02LogH3 q11EdgeS001G010082P02LogH2 q11EdgeS001G010082P02LogH3_exact hBridge32
theorem q11EdgeS001G010082P02LogH1_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 1 5 = q11EdgeS001G010082P02LogH1 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH1 = N3.frac (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017) (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH2 = N3.frac (5361061231742524786366723498084072392772157965343113762733335689288208915232) (26759662947732769499581927111034680225406692788098859175589982185018364862035) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26759662947732769499581927111034680225406692788098859175589982185018364862035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (5361061231742524786366723498084072392772157965343113762733335689288208915232 : Int) * (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) = (56172675860299113308675602540527996114042239955706027371397633588884389955130040393051250228948512 : Int) * 4395989992278366476119129 * 26759662947732769499581927111034680225406692788098859175589982185018364862035 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH2) = N3.frac (56172675860299113308675602540527996114042239955706027371397633588884389955130040393051250228948512) (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 + (56172675860299113308675602540527996114042239955706027371397633588884389955130040393051250228948512 : Int) * 3) * (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) = (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017 : Int) * 3 * 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH2)) = N3.frac (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017) (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017 : Int) * 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 = (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017 : Int) * 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH2)) = q11EdgeS001G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 1 4 q11EdgeS001G010082P02LogH2 q11EdgeS001G010082P02LogH1 q11EdgeS001G010082P02LogH2_exact hBridge32
theorem q11EdgeS001G010082P02LogH0_exact : hsum (q11EdgeS001G010082P02LogY ^ 2) 0 6 = q11EdgeS001G010082P02LogH0 := by
  have hBridge1 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt2 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge6 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge8 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P02LogH0 = N3.frac (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132) (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P02LogH1 = N3.frac (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017) (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515) := rfl
  have hInt19 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10477902309286086782041 : Int) * (39267909514185454742475673898140957548351177463037358961145097785016118332016970694848371892332071017 : Int) * (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) = (411445319779520874370791348302225277806581826440058082638037741612608567651055383991660693822647076794881594173234612205697 : Int) * 4395989992278366476119129 * 117635210514975466887500994886801288656711405669244958801321100454281701826185521963365961926309367515 := rfl
  have hBridge23 : ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH1) = N3.frac (411445319779520874370791348302225277806581826440058082638037741612608567651055383991660693822647076794881594173234612205697) (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 + (411445319779520874370791348302225277806581826440058082638037741612608567651055383991660693822647076794881594173234612205697 : Int) * 1) * (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) = (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132 : Int) * 1 * 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH1)) = N3.frac (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132) (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132 : Int) * 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 = (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132 : Int) * 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P02LogY ^ 2) * q11EdgeS001G010082P02LogH1)) = q11EdgeS001G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 0 5 q11EdgeS001G010082P02LogH1 q11EdgeS001G010082P02LogH0 q11EdgeS001G010082P02LogH1_exact hBridge32
theorem q11EdgeS001G010082P02LogP0_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P02LogP0 := by
  have hBridge1 : q11EdgeS001G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P02LogP1_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P02LogP1 := by
  have hBridge1 : q11EdgeS001G010082P02LogP1 = N3.frac (10477902309286086782041) (4395989992278366476119129) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10477902309286086782041 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 1 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP0 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10477902309286086782041 : Int) * 4395989992278366476119129 = (10477902309286086782041 : Int) * 4395989992278366476119129 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP0 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 0 q11EdgeS001G010082P02LogP0 q11EdgeS001G010082P02LogP1 q11EdgeS001G010082P02LogP0_exact hBridge19
theorem q11EdgeS001G010082P02LogP2_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P02LogP2 := by
  have hBridge1 : q11EdgeS001G010082P02LogP2 = N3.frac (109786436802942710189325392912196574640125681) (19324728012211552550333484062540917615852999718641) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP1 = N3.frac (10477902309286086782041) (4395989992278366476119129) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19324728012211552550333484062540917615852999718641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10477902309286086782041 : Int) * (10477902309286086782041 : Int) * (19324728012211552550333484062540917615852999718641 : Int) = (109786436802942710189325392912196574640125681 : Int) * 4395989992278366476119129 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP1 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (109786436802942710189325392912196574640125681) (19324728012211552550333484062540917615852999718641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19324728012211552550333484062540917615852999718641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19324728012211552550333484062540917615852999718641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109786436802942710189325392912196574640125681 : Int) * 19324728012211552550333484062540917615852999718641 = (109786436802942710189325392912196574640125681 : Int) * 19324728012211552550333484062540917615852999718641 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP1 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 1 q11EdgeS001G010082P02LogP1 q11EdgeS001G010082P02LogP2 q11EdgeS001G010082P02LogP1_exact hBridge19
theorem q11EdgeS001G010082P02LogP3_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P02LogP3 := by
  have hBridge1 : q11EdgeS001G010082P02LogP3 = N3.frac (1150331559705844449504151853544380087210561984699713852713093694921) (84951310945183395236768022574713270556846643771742410081238038682597983689) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP2 = N3.frac (109786436802942710189325392912196574640125681) (19324728012211552550333484062540917615852999718641) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (19324728012211552550333484062540917615852999718641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84951310945183395236768022574713270556846643771742410081238038682597983689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109786436802942710189325392912196574640125681 : Int) * (10477902309286086782041 : Int) * (84951310945183395236768022574713270556846643771742410081238038682597983689 : Int) = (1150331559705844449504151853544380087210561984699713852713093694921 : Int) * 19324728012211552550333484062540917615852999718641 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP2 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (1150331559705844449504151853544380087210561984699713852713093694921) (84951310945183395236768022574713270556846643771742410081238038682597983689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84951310945183395236768022574713270556846643771742410081238038682597983689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84951310945183395236768022574713270556846643771742410081238038682597983689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1150331559705844449504151853544380087210561984699713852713093694921 : Int) * 84951310945183395236768022574713270556846643771742410081238038682597983689 = (1150331559705844449504151853544380087210561984699713852713093694921 : Int) * 84951310945183395236768022574713270556846643771742410081238038682597983689 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP2 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 2 q11EdgeS001G010082P02LogP2 q11EdgeS001G010082P02LogP3 q11EdgeS001G010082P02LogP2_exact hBridge19
theorem q11EdgeS001G010082P02LogP4_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P02LogP4 := by
  have hBridge1 : q11EdgeS001G010082P02LogP4 = N3.frac (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761) (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP3 = N3.frac (1150331559705844449504151853544380087210561984699713852713093694921) (84951310945183395236768022574713270556846643771742410081238038682597983689) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (84951310945183395236768022574713270556846643771742410081238038682597983689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1150331559705844449504151853544380087210561984699713852713093694921 : Int) * (10477902309286086782041 : Int) * (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 : Int) = (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761 : Int) * 84951310945183395236768022574713270556846643771742410081238038682597983689 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP3 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761) (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761 : Int) * 373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 = (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761 : Int) * 373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP3 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 3 q11EdgeS001G010082P02LogP3 q11EdgeS001G010082P02LogP4 q11EdgeS001G010082P02LogP3_exact hBridge19
theorem q11EdgeS001G010082P02LogP5_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P02LogP5 := by
  have hBridge1 : q11EdgeS001G010082P02LogP5 = N3.frac (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201) (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP4 = N3.frac (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761) (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12053061705886533572450836110438433871606686008003023067171717754362286684994675475713761 : Int) * (10477902309286086782041 : Int) * (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 : Int) = (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201 : Int) * 373445112745953863134923793291432662402258430696015742226416191918354608972017530042431625162886881 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP4 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201) (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201 : Int) * 1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 = (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201 : Int) * 1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP4 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 4 q11EdgeS001G010082P02LogP4 q11EdgeS001G010082P02LogP5 q11EdgeS001G010082P02LogP4_exact hBridge19
theorem q11EdgeS001G010082P02LogP6_exact : (q11EdgeS001G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P02LogP6 := by
  have hBridge1 : q11EdgeS001G010082P02LogP6 = N3.frac (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241) (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721) := rfl
  have hBridge2 : q11EdgeS001G010082P02LogP5 = N3.frac (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201) (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649) := rfl
  have hBridge3 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hInt4 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge8 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge10 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge9.trans hBridge8
  have hInt11 : (1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126290803082076210647967318847362216698166717299068601632948688799815948998737479307487317953040199732111366201 : Int) * (10477902309286086782041 : Int) * (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 : Int) = (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241 : Int) * 1641660978296479420893864743967582509890731627332540252535236151694315670957405256860028928220709397008065536124630907246649 * 4395989992278366476119129 := rfl
  have hBridge15 : (q11EdgeS001G010082P02LogP5 * (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241) (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241 : Int) * 7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 = (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241 : Int) * 7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 := rfl
  have hBridge19 : (q11EdgeS001G010082P02LogP5 * (q11EdgeS001G010082P02LogY ^ 2)) = q11EdgeS001G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02LogY ^ 2) 5 q11EdgeS001G010082P02LogP5 q11EdgeS001G010082P02LogP6 q11EdgeS001G010082P02LogP5_exact hBridge19
def q11EdgeS001G010082P02LogPositive : QI := ⟨((1416802303257 : Rat) / 1099511627776), ((1416802303259 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P02LogPositive_exact : logPos q11EdgeS001G010082P02LogArgument q11EdgeS001G010082P02LogK = q11EdgeS001G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P02LogArgument q11EdgeS001G010082P02LogK q11EdgeS001G010082P02LogDown q11EdgeS001G010082P02LogUp q11EdgeS001G010082P02LogY q11EdgeS001G010082P02LogH0 q11EdgeS001G010082P02LogP6 q11EdgeS001G010082P02LogPositive
    q11EdgeS001G010082P02LogDown_exact q11EdgeS001G010082P02LogUp_exact q11EdgeS001G010082P02LogY_exact q11EdgeS001G010082P02LogH0_exact q11EdgeS001G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02LogDown = N3.frac (997150002597) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P02LogUp = N3.frac (498575001299) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082P02LogY = N3.frac (-102361625179) (2096661630373) := rfl
  have hBridge7 : q11EdgeS001G010082P02LogH0 = N3.frac (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132) (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435) := rfl
  have hBridge8 : q11EdgeS001G010082P02LogP6 = N3.frac (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241) (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (997150002597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 997150002596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096661630373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096661630372 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102361625179 : Int) * 1 < (0 : Int) * 2096661630373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102361625178 rfl
  have hBridge16 : q11EdgeS001G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P02LogY) = N3.frac (102361625179) (2096661630373) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102361625179) (2096661630373))
  have hInt18 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102361625179 : Int) * (517534653483170538455938185698090715893387044436190237631237425525322044919233711294900773083346107134335525473431970394900132 : Int) * (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) = (-52975688216987949441962349971221260316218662767351922487147666173579942335288402483469731668354806345613630859735449876318191924921623628 : Int) * 2096661630373 * 517123208163391017581567394349788490615580462609750179548599387783709436351582655910909112389523460057540643879258735782694435 := rfl
  have hBridge22 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0) = N3.frac (-52975688216987949441962349971221260316218662767351922487147666173579942335288402483469731668354806345613630859735449876318191924921623628) (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-52975688216987949441962349971221260316218662767351922487147666173579942335288402483469731668354806345613630859735449876318191924921623628 : Int) * (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) = (-105951376433975898883924699942442520632437325534703844974295332347159884670576804966939463336709612691227261719470899752636383849843247256 : Int) * 1 * 1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) = N3.frac (-105951376433975898883924699942442520632437325534703844974295332347159884670576804966939463336709612691227261719470899752636383849843247256) (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15131030889422401911803113806903031751848020102931513134373039601096980204131736518539399039809676096388631388741517438501023256855172619941952540904290923402933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102361625179 : Int) * (1323262697255280773517431944216712018627855869091168176935493340101786019005707355802878471195195934293513943256674109120084221196241 : Int) * (15131030889422401911803113806903031751848020102931513134373039601096980204131736518539399039809676096388631388741517438501023256855172619941952540904290923402933 : Int) = (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 2096661630373 * 7216725231305236124594057998967362281644460661913352851065128228463687473936736797516057092310210685239145051339216969574387321240731700288310048721 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) = N3.frac (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139) (15131030889422401911803113806903031751848020102931513134373039601096980204131736518539399039809676096388631388741517438501023256855172619941952540904290923402933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096661630373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102361625179 : Int) * (-102361625179 : Int) * (4395989992278366476119129 : Int) = (10477902309286086782041 : Int) * 2096661630373 * 2096661630373 := rfl
  have hBridge37 : (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) = N3.frac (10477902309286086782041) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P02LogY ^ 2) = (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogY) := pow_two q11EdgeS001G010082P02LogY
  have hBridge39 : (q11EdgeS001G010082P02LogY ^ 2) = N3.frac (10477902309286086782041) (4395989992278366476119129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4395989992278366476119129 - (10477902309286086782041 : Int) * 1) * (4395989992278366476119129 : Int) = (4385512089969080389337088 : Int) * 1 * 4395989992278366476119129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2)) = N3.frac (4385512089969080389337088) (4395989992278366476119129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15131030889422401911803113806903031751848020102931513134373039601096980204131736518539399039809676096388631388741517438501023256855172619941952540904290923402933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4395989992278366476119129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15094965870217026340443815639999886484482220545501151871670377324994069923471130932632410243712329705633915774538871405685307469782483721102660417445257885515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4385512089969080389337088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 4395989992278366476119129 * (15094965870217026340443815639999886484482220545501151871670377324994069923471130932632410243712329705633915774538871405685307469782483721102660417445257885515776 : Int) = (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 15131030889422401911803113806903031751848020102931513134373039601096980204131736518539399039809676096388631388741517438501023256855172619941952540904290923402933 * (4385512089969080389337088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))) = N3.frac (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139) (15094965870217026340443815639999886484482220545501151871670377324994069923471130932632410243712329705633915774538871405685307469782483721102660417445257885515776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15094965870217026340443815639999886484482220545501151871670377324994069923471130932632410243712329705633915774538871405685307469782483721102660417445257885515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * (7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 : Int) = (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 1 * 15094965870217026340443815639999886484482220545501151871670377324994069923471130932632410243712329705633915774538871405685307469782483721102660417445257885515776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2)))) = N3.frac (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139) (7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G010082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G010082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498575001299 : Int) * 1099511627776 - (997150002597 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997150002597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (997150002597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (997150002597 : Int) = (1 : Int) * 1099511627776 * (997150002597 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) / q11EdgeS001G010082P02LogDown) = N3.frac (1) (997150002597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-105951376433975898883924699942442520632437325534703844974295332347159884670576804966939463336709612691227261719470899752636383849843247256 : Int) * 7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 - (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255) * (12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480 : Int) = (-1229235561640387569708631901116940235780244185857274778069555580845774914394631107555220151170640406377131129039835008638141549690894550444916163794034438991741 : Int) * 1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 * 7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) = N3.frac (-1229235561640387569708631901116940235780244185857274778069555580845774914394631107555220151170640406377131129039835008638141549690894550444916163794034438991741) (12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1229235561640387569708631901116940235780244185857274778069555580845774914394631107555220151170640406377131129039835008638141549690894550444916163794034438991741 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480) * (1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000 : Int) = (1545825274245786760469579553250806157623077827952081933362354850126981138136704254757558340560548235432637689878835202305159166661669460695489261225537834833660394553529477907 : Int) * 12579138225180855283703179699999905403735183787917626559725314437495058269559275777193675203093608088028263145449059504737756224818736434252217014537714904596480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogK : Rat) * L2.lo)) = N3.frac (1545825274245786760469579553250806157623077827952081933362354850126981138136704254757558340560548235432637689878835202305159166661669460695489261225537834833660394553529477907) (1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-105951376433975898883924699942442520632437325534703844974295332347159884670576804966939463336709612691227261719470899752636383849843247256 : Int) * 7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 + (135451320229797602617196558096552312398569048360345448306723722140949790185924786616457436677771194371617386430449949747903806551001748245752139 : Int) * 1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255) * (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) = (-3687706684921161354612693405374794535375151592048700348518183139082841675946671913167758594264055054557026609407561309740560344573186172296682981364620859453833 : Int) * 1084232388731571673894872600550204964981773743131124377898595873579221885910614164181036165019240551608775310788598804324846948325974074255 * 7547482935108513170221907819999943242241110272750575935835188662497034961735565466316205121856164852816957887269435702842653734891241860551330208722628942757888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) = N3.frac (-3687706684921161354612693405374794535375151592048700348518183139082841675946671913167758594264055054557026609407561309740560344573186172296682981364620859453833) (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997150002597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3687706684921161354612693405374794535375151592048700348518183139082841675946671913167758594264055054557026609407561309740560344573186172296682981364620859453833 : Int) * 997150002597 + (1 : Int) * 37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440) * (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) = (-3687706684883316081005654955499017887155116731913540122280664438646257532860199311038581961257878140660181221177127256486877405983807766682843047629862454866313 : Int) * 37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 * 997150002597 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) / q11EdgeS001G010082P02LogDown)) = N3.frac (-3687706684883316081005654955499017887155116731913540122280664438646257532860199311038581961257878140660181221177127256486877405983807766682843047629862454866313) (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3687706684883316081005654955499017887155116731913540122280664438646257532860199311038581961257878140660181221177127256486877405983807766682843047629862454866313 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440) * (3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000 : Int) = (4637475822740969617136021715744820354267227992967486534602294100420098704029753677115620963785164025177457729933988995621276299686848805830701104017833719412863899084861570759 : Int) * 37737414675542565851109539099999716211205551363752879679175943312485174808677827331581025609280824264084789436347178514213268674456209302756651043613144713789440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) / q11EdgeS001G010082P02LogDown)) + ((q11EdgeS001G010082P02LogK : Rat) * L2.hi)) = N3.frac (4637475822740969617136021715744820354267227992967486534602294100420098704029753677115620963785164025177457729933988995621276299686848805830701104017833719412863899084861570759) (3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416802303257 : Int) * 1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000 ≤ (1545825274245786760469579553250806157623077827952081933362354850126981138136704254757558340560548235432637689878835202305159166661669460695489261225537834833660394553529477907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289576064219916900563230964212181726762541282616489530674787532798650306602278729620216067311148126671774510112047194342798734216738831558805244377072275933601019524999544832 rfl
  have hInt115 : (1545825274245786760469579553250806157623077827952081933362354850126981138136704254757558340560548235432637689878835202305159166661669460695489261225537834833660394553529477907 : Int) * 1099511627776 < ((1416802303257 : Int)+1) * 1199640104787908104296033830642691173909681681434404998753100818395143343883445337027900238332138832857919992966562223886275885087846415925237370923778048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 910064040567991203732802866430509447147140398817915468078313285596493037281166607407684171020990706186145482854515029543477150871107584366432126546705772066398980475000455167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogK : Rat) * L2.lo))) = N3.frac (1416802303257) 1099511627776 := root129_rdn_cert (1416802303257 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416802303259 : Int)-1) * 3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000 < (4637475822740969617136021715744820354267227992967486534602294100420098704029753677115620963785164025177457729933988995621276299686848805830701104017833719412863899084861570759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238314478991092096911135104582308873368941869384162421612737168942616868710536819191327286447985794816484663669827141887116321406255988412993868200595524742342424856293801983 rfl
  have hInt119 : (4637475822740969617136021715744820354267227992967486534602294100420098704029753677115620963785164025177457729933988995621276299686848805830701104017833719412863899084861570759 : Int) * 1099511627776 ≤ (1416802303259 : Int) * 3598920314363724312888101491928073521729045044303214996259302455185430031650336011083700714996416498573759978899686671658827655263539247775712112771334144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360605835372632215976966387345764648360103174919052574646565286242813162939799191892373428548430703757275315229859529771711333857283259362718244570738619257657575143706198016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) / q11EdgeS001G010082P02LogDown)) + ((q11EdgeS001G010082P02LogK : Rat) * L2.hi))) = N3.frac (1416802303259) 1099511627776 := root129_rup_cert (1416802303259 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P02LogPositive.lo = N3.frac (1416802303257) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082P02LogPositive.hi = N3.frac (1416802303259) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416802303257 : Int) * 1099511627776 = (1416802303257 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogK : Rat) * L2.lo))) = q11EdgeS001G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416802303259 : Int) * 1099511627776 = (1416802303259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P02LogY * q11EdgeS001G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P02LogY) * q11EdgeS001G010082P02LogP6) / ((1 : Rat) - (q11EdgeS001G010082P02LogY ^ 2))))) + ((q11EdgeS001G010082P02LogUp - q11EdgeS001G010082P02LogDown) / q11EdgeS001G010082P02LogDown)) + ((q11EdgeS001G010082P02LogK : Rat) * L2.hi))) = q11EdgeS001G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P02LogValue : QI := ⟨((1416802303257 : Rat) / 1099511627776), ((1416802303259 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P02LogValue_exact : logI q11EdgeS001G010082P02LogArgument = q11EdgeS001G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P02LogArgument q11EdgeS001G010082P02LogK q11EdgeS001G010082P02LogPositive q11EdgeS001G010082P02LogValue q11EdgeS001G010082P02LogK_exact q11EdgeS001G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02LogArgument = N3.frac (355323659509794514474001174707910821876601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (355323659509794514474001174707910821876601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355323659509794514474001174707910821876600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P02LogPositive.lo = N3.frac (1416802303257) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082P02LogPositive.hi = N3.frac (1416802303259) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082P02LogValue.lo = N3.frac (1416802303257) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082P02LogValue.hi = N3.frac (1416802303259) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1416802303257 : Int) * 1099511627776 = (1416802303257 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082P02LogPositive.lo = q11EdgeS001G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416802303259 : Int) * 1099511627776 = (1416802303259 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082P02LogPositive.hi = q11EdgeS001G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P02AtanMagnitude : Rat := ((595444863538477912949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082P02AtanReduced : Rat := ((27732183387500000000 : Rat) / 595444863538477912949)
def q11EdgeS001G010082P02AtanRatio : Rat := ((27732183387500000000 : Rat) / 595444863538477912949)
def q11EdgeS001G010082P02AtanDown : Rat := ((25604266629 : Rat) / 549755813888)
def q11EdgeS001G010082P02AtanUp : Rat := ((51208533259 : Rat) / 1099511627776)
def q11EdgeS001G010082P02AtanIndex : Nat := 0
theorem q11EdgeS001G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P02AtanArgument = q11EdgeS001G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P02AtanArgument = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (595444863538477912949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595444863538477912949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P02AtanMagnitude = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595444863538477912949 : Int) * 27732183387500000000 = (595444863538477912949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082P02AtanArgument = q11EdgeS001G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P02AtanMagnitude = q11EdgeS001G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P02AtanMagnitude = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (595444863538477912949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567712680150977912948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (595444863538477912949 : Int) = (27732183387500000000 : Int) * 1 * (595444863538477912949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P02AtanMagnitude) = N3.frac (27732183387500000000) (595444863538477912949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P02AtanReduced = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hInt14 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 595444863538477912949 = (27732183387500000000 : Int) * 595444863538477912949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P02AtanMagnitude) = q11EdgeS001G010082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P02AtanIndex_exact : atIdx q11EdgeS001G010082P02AtanReduced = q11EdgeS001G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P02AtanReduced = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595444863538477912949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595444863538477912948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 595444863538477912949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373587396438477912948 rfl
  have hBridge13 : q11EdgeS001G010082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P02AtanIndex]
theorem q11EdgeS001G010082P02AtanRatio_exact : (q11EdgeS001G010082P02AtanReduced - (q11EdgeS001G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P02AtanReduced * ((q11EdgeS001G010082P02AtanIndex : Rat) / 4)) = q11EdgeS001G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P02AtanReduced = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 595444863538477912949) * (595444863538477912949 : Int) = (27732183387500000000 : Int) * 595444863538477912949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P02AtanReduced - ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (595444863538477912949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595444863538477912949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P02AtanReduced * ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P02AtanReduced * ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (595444863538477912949 : Int) = (27732183387500000000 : Int) * 595444863538477912949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P02AtanReduced - ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P02AtanReduced * ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (595444863538477912949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P02AtanRatio = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hInt35 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595444863538477912949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 595444863538477912949 = (27732183387500000000 : Int) * 595444863538477912949 := rfl
  have hBridge38 : ((q11EdgeS001G010082P02AtanReduced - ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P02AtanReduced * ((q11EdgeS001G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P02AtanDown_exact : rdn q11EdgeS001G010082P02AtanRatio = q11EdgeS001G010082P02AtanDown := by
  have hBridge1 : q11EdgeS001G010082P02AtanRatio = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hInt2 : 0 < (595444863538477912949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51208533258 : Int) * 595444863538477912949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357253003252704642158 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((51208533258 : Int)+1) * 595444863538477912949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238191860285773270790 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P02AtanRatio) = N3.frac (51208533258) 1099511627776 := root129_rdn_cert (51208533258 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51208533258 : Int) * 549755813888 = (25604266629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P02AtanRatio) = q11EdgeS001G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P02AtanUp_exact : rup q11EdgeS001G010082P02AtanRatio = q11EdgeS001G010082P02AtanUp := by
  have hBridge1 : q11EdgeS001G010082P02AtanRatio = N3.frac (27732183387500000000) (595444863538477912949) := rfl
  have hInt2 : 0 < (595444863538477912949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51208533259 : Int)-1) * 595444863538477912949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357253003252704642157 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (51208533259 : Int) * 595444863538477912949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238191860285773270791 rfl
  have hBridge5 : (rup q11EdgeS001G010082P02AtanRatio) = N3.frac (51208533259) 1099511627776 := root129_rup_cert (51208533259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P02AtanUp = N3.frac (51208533259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51208533259 : Int) * 1099511627776 = (51208533259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P02AtanRatio) = q11EdgeS001G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P02AtanH0 : Rat := ((970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G010082P02AtanH1 : Rat := ((3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G010082P02AtanH2 : Rat := ((2122449853065208942890877549982588261967356375726642503798964411799062213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G010082P02AtanH3 : Rat := ((1003090216872476328936233564772647275841948278551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G010082P02AtanH4 : Rat := ((3318645797713749923229215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P02AtanP1 : Rat := ((655578469608923023641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G010082P02AtanP2 : Rat := ((429783129814777608525622419978097844896881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G010082P02AtanP3 : Rat := ((281756566507705001089415691028721422684259613565543620370163721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G010082P02AtanP4 : Rat := ((184713538673385981726420712016210426894007274335001288144742187742201081653523528161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G010082P02AtanP5 : Rat := ((121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G010082P02AtanP6 : Rat := ((79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G010082P02AtanH6_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 6 0 = q11EdgeS001G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P02AtanH5_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 5 1 = q11EdgeS001G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-655578469608923023641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH6)) = q11EdgeS001G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 5 0 q11EdgeS001G010082P02AtanH6 q11EdgeS001G010082P02AtanH5 q11EdgeS001G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f190cfd67a74f93 : q11EdgeS001G010082P02AtanH4 = N3.frac (3318645797713749923229215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanH4_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 4 2 = q11EdgeS001G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH4 = N3.frac (3318645797713749923229215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f190cfd67a74f93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-655578469608923023641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-655578469608923023641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH5) = N3.frac (-655578469608923023641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-655578469608923023641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318645797713749923229215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH5)) = N3.frac (3318645797713749923229215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318645797713749923229215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318645797713749923229215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH5)) = q11EdgeS001G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 4 1 q11EdgeS001G010082P02AtanH5 q11EdgeS001G010082P02AtanH4 q11EdgeS001G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_366bff5f386fae64 : q11EdgeS001G010082P02AtanH3 = N3.frac (1003090216872476328936233564772647275841948278551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanH3_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 3 3 = q11EdgeS001G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH3 = N3.frac (1003090216872476328936233564772647275841948278551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366bff5f386fae64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH4 = N3.frac (3318645797713749923229215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f190cfd67a74f93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-655578469608923023641 : Int) * (3318645797713749923229215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-241736970359918189828536817113900024500763535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH4) = N3.frac (-241736970359918189828536817113900024500763535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-241736970359918189828536817113900024500763535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003090216872476328936233564772647275841948278551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH4)) = N3.frac (1003090216872476328936233564772647275841948278551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003090216872476328936233564772647275841948278551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003090216872476328936233564772647275841948278551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH4)) = q11EdgeS001G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 3 2 q11EdgeS001G010082P02AtanH4 q11EdgeS001G010082P02AtanH3 q11EdgeS001G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab5fb7bfa894ca2e : q11EdgeS001G010082P02AtanH2 = N3.frac (2122449853065208942890877549982588261967356375726642503798964411799062213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanH2_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 2 4 = q11EdgeS001G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH2 = N3.frac (2122449853065208942890877549982588261967356375726642503798964411799062213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab5fb7bfa894ca2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH3 = N3.frac (1003090216872476328936233564772647275841948278551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_366bff5f386fae64
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-655578469608923023641 : Int) * (1003090216872476328936233564772647275841948278551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-657604349256940727805451119747115477517037540367311038218609826224191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH3) = N3.frac (-657604349256940727805451119747115477517037540367311038218609826224191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-657604349256940727805451119747115477517037540367311038218609826224191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122449853065208942890877549982588261967356375726642503798964411799062213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH3)) = N3.frac (2122449853065208942890877549982588261967356375726642503798964411799062213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122449853065208942890877549982588261967356375726642503798964411799062213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122449853065208942890877549982588261967356375726642503798964411799062213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH3)) = q11EdgeS001G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 2 3 q11EdgeS001G010082P02AtanH3 q11EdgeS001G010082P02AtanH2 q11EdgeS001G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4d601564296cdd5 : q11EdgeS001G010082P02AtanH1 = N3.frac (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanH1_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 1 5 = q11EdgeS001G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH1 = N3.frac (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4d601564296cdd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH2 = N3.frac (2122449853065208942890877549982588261967356375726642503798964411799062213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab5fb7bfa894ca2e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-655578469608923023641 : Int) * (2122449853065208942890877549982588261967356375726642503798964411799062213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1391432426494173218000373139730602638689214172156578702697718184767046980071529916268228777533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH2) = N3.frac (-1391432426494173218000373139730602638689214172156578702697718184767046980071529916268228777533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1391432426494173218000373139730602638689214172156578702697718184767046980071529916268228777533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH2)) = N3.frac (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH2)) = q11EdgeS001G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 1 4 q11EdgeS001G010082P02AtanH2 q11EdgeS001G010082P02AtanH1 q11EdgeS001G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40ae5ff6e858f5d9 : q11EdgeS001G010082P02AtanH0 = N3.frac (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanH0_exact : hsum (-q11EdgeS001G010082P02AtanDown ^ 2) 0 6 = q11EdgeS001G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge8 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (-655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P02AtanH0 = N3.frac (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_40ae5ff6e858f5d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P02AtanH1 = N3.frac (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4d601564296cdd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-655578469608923023641 : Int) * (3208149955960948658947886993374861176935655955558965093695074888459583993534576862434165639724361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-701064679468270839032713585009005357105604148558120630237244298444753236403014833401831420445944405009098653975539467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH1) = N3.frac (-701064679468270839032713585009005357105604148558120630237244298444753236403014833401831420445944405009098653975539467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-701064679468270839032713585009005357105604148558120630237244298444753236403014833401831420445944405009098653975539467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH1)) = N3.frac (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P02AtanDown ^ 2)) * q11EdgeS001G010082P02AtanH1)) = q11EdgeS001G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P02AtanDown ^ 2) 0 5 q11EdgeS001G010082P02AtanH1 q11EdgeS001G010082P02AtanH0 q11EdgeS001G010082P02AtanH1_exact hBridge33
theorem q11EdgeS001G010082P02AtanP0_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c40b082436c19175 : q11EdgeS001G010082P02AtanP1 = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP1_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP1 = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c40b082436c19175
  have hBridge2 : q11EdgeS001G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP0 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (655578469608923023641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (655578469608923023641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP0 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 0 q11EdgeS001G010082P02AtanP0 q11EdgeS001G010082P02AtanP1 q11EdgeS001G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c3f83c763a9d35d : q11EdgeS001G010082P02AtanP2 = N3.frac (429783129814777608525622419978097844896881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP2_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP2 = N3.frac (429783129814777608525622419978097844896881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c3f83c763a9d35d
  have hBridge2 : q11EdgeS001G010082P02AtanP1 = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c40b082436c19175
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (655578469608923023641 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (429783129814777608525622419978097844896881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP1 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (429783129814777608525622419978097844896881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429783129814777608525622419978097844896881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (429783129814777608525622419978097844896881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP1 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 1 q11EdgeS001G010082P02AtanP1 q11EdgeS001G010082P02AtanP2 q11EdgeS001G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9f4322114be98b2 : q11EdgeS001G010082P02AtanP3 = N3.frac (281756566507705001089415691028721422684259613565543620370163721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP3_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP3 = N3.frac (281756566507705001089415691028721422684259613565543620370163721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9f4322114be98b2
  have hBridge2 : q11EdgeS001G010082P02AtanP2 = N3.frac (429783129814777608525622419978097844896881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c3f83c763a9d35d
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429783129814777608525622419978097844896881 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (281756566507705001089415691028721422684259613565543620370163721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP2 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (281756566507705001089415691028721422684259613565543620370163721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281756566507705001089415691028721422684259613565543620370163721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (281756566507705001089415691028721422684259613565543620370163721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP2 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 2 q11EdgeS001G010082P02AtanP2 q11EdgeS001G010082P02AtanP3 q11EdgeS001G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80edc2f8c1f742d2 : q11EdgeS001G010082P02AtanP4 = N3.frac (184713538673385981726420712016210426894007274335001288144742187742201081653523528161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP4_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP4 = N3.frac (184713538673385981726420712016210426894007274335001288144742187742201081653523528161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80edc2f8c1f742d2
  have hBridge2 : q11EdgeS001G010082P02AtanP3 = N3.frac (281756566507705001089415691028721422684259613565543620370163721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9f4322114be98b2
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281756566507705001089415691028721422684259613565543620370163721 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (184713538673385981726420712016210426894007274335001288144742187742201081653523528161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP3 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (184713538673385981726420712016210426894007274335001288144742187742201081653523528161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184713538673385981726420712016210426894007274335001288144742187742201081653523528161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (184713538673385981726420712016210426894007274335001288144742187742201081653523528161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP3 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 3 q11EdgeS001G010082P02AtanP3 q11EdgeS001G010082P02AtanP4 q11EdgeS001G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_697a0cd40bdddaf5 : q11EdgeS001G010082P02AtanP5 = N3.frac (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP5_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP5 = N3.frac (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_697a0cd40bdddaf5
  have hBridge2 : q11EdgeS001G010082P02AtanP4 = N3.frac (184713538673385981726420712016210426894007274335001288144742187742201081653523528161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80edc2f8c1f742d2
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184713538673385981726420712016210426894007274335001288144742187742201081653523528161 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP4 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP4 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 4 q11EdgeS001G010082P02AtanP4 q11EdgeS001G010082P02AtanP5 q11EdgeS001G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c6c760b424144d1 : q11EdgeS001G010082P02AtanP6 = N3.frac (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanP6_exact : (q11EdgeS001G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P02AtanP6 = N3.frac (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c6c760b424144d1
  have hBridge2 : q11EdgeS001G010082P02AtanP5 = N3.frac (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_697a0cd40bdddaf5
  have hBridge3 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25604266629 : Int) * (25604266629 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (655578469608923023641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P02AtanDown ^ 2) = (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanDown) := pow_two q11EdgeS001G010082P02AtanDown
  have hBridge10 : (q11EdgeS001G010082P02AtanDown ^ 2) = N3.frac (655578469608923023641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121094218999546999422695847161792408062368668734213431306075895774469052016955312704351044218330332254201 : Int) * (655578469608923023641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P02AtanP5 * (q11EdgeS001G010082P02AtanDown ^ 2)) = N3.frac (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P02AtanP5 * (q11EdgeS001G010082P02AtanDown ^ 2)) = q11EdgeS001G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P02AtanDown ^ 2) 5 q11EdgeS001G010082P02AtanP5 q11EdgeS001G010082P02AtanP6 q11EdgeS001G010082P02AtanP5_exact hBridge19
def q11EdgeS001G010082P02AtanSeries : QI := ⟨((97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Rat) / (5005 * 2 ^ 507)), ((97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G010082P02AtanShifted : QI := ⟨((97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Rat) / (5005 * 2 ^ 507)), ((97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G010082P02AtanPositive : QI := ⟨((60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G010082P02AtanValue : QI := ⟨((837968635373 : Rat) / 549755813888), ((418984317687 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fab69308c7907121 : q11EdgeS001G010082P02AtanSeries.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e631f1651c1cbcd5 : q11EdgeS001G010082P02AtanSeries.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanSeries_exact : atser q11EdgeS001G010082P02AtanRatio = q11EdgeS001G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P02AtanRatio q11EdgeS001G010082P02AtanDown q11EdgeS001G010082P02AtanUp q11EdgeS001G010082P02AtanH0 q11EdgeS001G010082P02AtanP6 q11EdgeS001G010082P02AtanSeries
    q11EdgeS001G010082P02AtanDown_exact q11EdgeS001G010082P02AtanUp_exact q11EdgeS001G010082P02AtanH0_exact q11EdgeS001G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02AtanDown = N3.frac (25604266629) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P02AtanUp = N3.frac (51208533259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P02AtanH0 = N3.frac (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_40ae5ff6e858f5d9
  have hBridge7 : q11EdgeS001G010082P02AtanP6 = N3.frac (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c6c760b424144d1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25604266629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25604266629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25604266629 : Int) * (970164367999691696951522834482529638800059171475710485268008705182169831213288254631845689099918376984466215027184406773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (24840347152219381598544257141672524114231778647440922662013071411377330375144959039427821258098549146447209960798476034167085478217 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) = N3.frac (24840347152219381598544257141672524114231778647440922662013071411377330375144959039427821258098549146447209960798476034167085478217) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25604266629 : Int) * (79386762770210791553724416232742698866603549608839845088975048926359372598774196509678045817916399497591807671041220344565841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) = N3.frac (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat)) = N3.frac (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24840347152219381598544257141672524114231778647440922662013071411377330375144959039427821258098549146447209960798476034167085478217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) - ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat))) = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24840347152219381598544257141672524114231778647440922662013071411377330375144959039427821258098549146447209960798476034167085478217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2032639840781647765474701131210519781733573387822564049017173381038825562292171165999037864069609877968022287015426927751803044209619989 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (97597945381653391600467086087475943017474333696733924904555019171958043104259984299302546195354791238879154279724711390017701934879113131239549757329642389 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) + ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat))) = N3.frac (97597945381653391600467086087475943017474333696733924904555019171958043104259984299302546195354791238879154279724711390017701934879113131239549757329642389) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51208533259 : Int) * 549755813888 - (25604266629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G010082P02AtanUp - q11EdgeS001G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((97597945381653391600467086087475943017474333696733924904555019171958043104259984299302546195354791238879154279724711390017701934879113131239549757329642389 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) + ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P02AtanUp - q11EdgeS001G010082P02AtanDown)) = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P02AtanSeries.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab69308c7907121
  have hBridge52 : q11EdgeS001G010082P02AtanSeries.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e631f1651c1cbcd5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) - ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat))) = q11EdgeS001G010082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanH0) + ((q11EdgeS001G010082P02AtanDown * q11EdgeS001G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P02AtanUp - q11EdgeS001G010082P02AtanDown)) = q11EdgeS001G010082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec60002d095aebf4 : q11EdgeS001G010082P02AtanShifted.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce3ae819e75578c0 : q11EdgeS001G010082P02AtanShifted.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanShifted_exact : atanS q11EdgeS001G010082P02AtanReduced = q11EdgeS001G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P02AtanReduced q11EdgeS001G010082P02AtanRatio q11EdgeS001G010082P02AtanIndex q11EdgeS001G010082P02AtanSeries q11EdgeS001G010082P02AtanShifted
    q11EdgeS001G010082P02AtanIndex_exact q11EdgeS001G010082P02AtanRatio_exact q11EdgeS001G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02AtanSeries.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab69308c7907121
  have hBridge5 : q11EdgeS001G010082P02AtanSeries.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e631f1651c1cbcd5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P02AtanSeries.lo) = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P02AtanSeries.hi) = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P02AtanShifted.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec60002d095aebf4
  have hBridge17 : q11EdgeS001G010082P02AtanShifted.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce3ae819e75578c0
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P02AtanSeries.lo) = q11EdgeS001G010082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P02AtanSeries.hi) = q11EdgeS001G010082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7f13c89c69d7a988 : q11EdgeS001G010082P02AtanPositive.lo = N3.frac (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_966f85d49d137570 : q11EdgeS001G010082P02AtanPositive.hi = N3.frac (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P02AtanPositive_exact : atanP q11EdgeS001G010082P02AtanMagnitude = q11EdgeS001G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P02AtanMagnitude q11EdgeS001G010082P02AtanReduced q11EdgeS001G010082P02AtanShifted q11EdgeS001G010082P02AtanPositive
    q11EdgeS001G010082P02AtanReduced_exact q11EdgeS001G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02AtanMagnitude = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (595444863538477912949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567712680150977912948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P02AtanShifted.lo = N3.frac (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec60002d095aebf4
  have hBridge24 : q11EdgeS001G010082P02AtanShifted.hi = N3.frac (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce3ae819e75578c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (97597945383560661069989979290364724039827214233876470522723742390958297081667819449789964033331125717130225729389620299961871874770680162278958676758107029 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P02AtanShifted.hi) = N3.frac (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (97597945381653390035334408685607163601954462664633692969703510548583725361036480899406863230382993419619998946125105354640540933000378762351205715922250859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P02AtanShifted.lo) = N3.frac (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P02AtanPositive.lo = N3.frac (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f13c89c69d7a988
  have hBridge46 : q11EdgeS001G010082P02AtanPositive.hi = N3.frac (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_966f85d49d137570
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P02AtanShifted.hi) = q11EdgeS001G010082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P02AtanShifted.lo) = q11EdgeS001G010082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P02AtanValue_exact : atanI q11EdgeS001G010082P02AtanArgument = q11EdgeS001G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P02AtanArgument q11EdgeS001G010082P02AtanMagnitude q11EdgeS001G010082P02AtanPositive q11EdgeS001G010082P02AtanValue
    q11EdgeS001G010082P02AtanMagnitude_exact q11EdgeS001G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02AtanArgument = N3.frac (595444863538477912949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (595444863538477912949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595444863538477912949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P02AtanPositive.lo = N3.frac (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f13c89c69d7a988
  have hBridge10 : q11EdgeS001G010082P02AtanPositive.hi = N3.frac (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_966f85d49d137570
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1675937270746 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30456169074156095353864335749716342357488705324735196731183664478791030677210344660059529637310642841568501310212295526675627398011874521085517863696051749133473697234944 rfl
  have hInt13 : (60967712198845312586329756906412818714801426090087843491007164206234243782088825947000516121664843407628322825352870894846251909288874648752386729011120616579396348014719 : Int) * 1099511627776 < ((1675937270746 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9542170751332649908381793236177538884806932957602545630544541813496932337939548277417928400021267086508129192860063251159168424771710420886916903356748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P02AtanPositive.lo) = N3.frac (1675937270746) 1099511627776 := root129_rdn_cert (1675937270746 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1675937270748 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30456202117260540790007171028179874500774548886686858390640995390881050222821977124218605701450234512927023578277890467287457634486250871948381017526023023354471207927807 rfl
  have hInt17 : (60967712198881690894533280454538476408204651050531739654135074431992981667646081071296106266386667783385775171067494367851681199457020816877243252086293732520032447631233 : Int) * 1099511627776 ≤ (1675937270748 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9542137708228204472238957957714006741521089395650883971087210901406912792327915813258852335881675415149606924794468310547338188297334070024053749526776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G010082P02AtanPositive.hi) = N3.frac (1675937270748) 1099511627776 := root129_rup_cert (1675937270748 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P02AtanValue.lo = N3.frac (837968635373) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G010082P02AtanValue.hi = N3.frac (418984317687) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675937270746 : Int) * 549755813888 = (837968635373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P02AtanPositive.lo) = q11EdgeS001G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675937270748 : Int) * 274877906944 = (418984317687 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P02AtanPositive.hi) = q11EdgeS001G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P02 : EV := ⟨⟨((-148902245809 : Rat) / 274877906944), ((-595608983233 : Rat) / 1099511627776)⟩, ⟨((1416802303257 : Rat) / 2199023255552), ((1416802303259 : Rat) / 2199023255552)⟩, ⟨((837968635373 : Rat) / 549755813888), ((418984317687 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G010082P02AtU_exact : edge q11EdgeS001G010082P02U q11EdgeS001G010082Y = q11EdgeS001G010082P02 := by
  refine q11Edge082_exact q11EdgeS001G010082P02U q11EdgeS001G010082Y q11EdgeS001G010082P02LogArgument q11EdgeS001G010082P02AtanArgument q11EdgeS001G010082P02LogValue q11EdgeS001G010082P02AtanValue q11EdgeS001G010082P02
    q11EdgeS001G010082P02LogArgument_exact q11EdgeS001G010082P02AtanArgument_exact q11EdgeS001G010082P02LogValue_exact q11EdgeS001G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P02U = N3.frac (595444863538477912949) (312969296311169005000) := rfl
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
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (595444863538477912949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595444863538477912949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P02LogValue.lo = N3.frac (1416802303257) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082P02LogValue.hi = N3.frac (1416802303259) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1416802303257 : Int) * (2199023255552 : Int) = (1416802303257 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) = N3.frac (1416802303257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1416802303259 : Int) * (2199023255552 : Int) = (1416802303259 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) = N3.frac (1416802303259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P02AtanValue.lo = N3.frac (837968635373) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G010082P02AtanValue.hi = N3.frac (418984317687) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1416802303257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782220952295 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-782220952295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595444863538477912949 : Int) * (-782220952295 : Int) * (137645352172401081958795313152000 : Int) = (-93153889639246903288358178353591 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-93153889639246903288358178353591) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (837968635373 : Int) * (1075354313846883452803088384 : Int) = (145241874182107221662734375 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.lo) = N3.frac (145241874182107221662734375) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-93153889639246903288358178353591 : Int) * 1075354313846883452803088384 + (145241874182107221662734375 : Int) * 137645352172401081958795313152000) * (137645352172401081958795313152000 : Int) = (-74562929743937178915528178353591 : Int) * 137645352172401081958795313152000 * 1075354313846883452803088384 := rfl
  have hBridge57 : ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.lo)) = N3.frac (-74562929743937178915528178353591) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1416802303259 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-782220952293 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-782220952293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595444863538477912949 : Int) * (-782220952293 : Int) * (688226760862005409793976565760000 : Int) = (-465769448195043626714713935942057 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-465769448195043626714713935942057) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (418984317687 : Int) * (537677156923441726401544192 : Int) = (72620937091140273904453125 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.hi) = N3.frac (72620937091140273904453125) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-465769448195043626714713935942057 : Int) * 537677156923441726401544192 + (72620937091140273904453125 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-372814648718384076117013935942057 : Int) * 688226760862005409793976565760000 * 537677156923441726401544192 := rfl
  have hBridge77 : ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.hi)) = N3.frac (-372814648718384076117013935942057) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137645352172401081958795313152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-595608983236 : Int) * 137645352172401081958795313152000 ≤ (-74562929743937178915528178353591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61057749766645929552050214928384 rfl
  have hInt80 : (-74562929743937178915528178353591 : Int) * 1099511627776 < ((-595608983236 : Int)+1) * 137645352172401081958795313152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76587602405755152406745098223615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.lo))) = N3.frac (-595608983236) 1099511627776 := root129_rdn_cert (-595608983236 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-595608983233 : Int)-1) * 688226760862005409793976565760000 < (-372814648718384076117013935942057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360199761822009593809054380064767 rfl
  have hInt84 : (-372814648718384076117013935942057 : Int) * 1099511627776 ≤ (-595608983233 : Int) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328026999039995815984922185695232 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.hi))) = N3.frac (-595608983233) 1099511627776 := root129_rup_cert (-595608983233 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P02.g.lo = N3.frac (-148902245809) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-595608983236 : Int) * 274877906944 = (-148902245809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.lo))) = q11EdgeS001G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P02.g.hi = N3.frac (-595608983233) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-595608983233 : Int) * 1099511627776 = (-595608983233 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P02AtanValue.hi))) = q11EdgeS001G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P02.l.lo = N3.frac (1416802303257) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1416802303257 : Int) * 2199023255552 = (1416802303257 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.lo) = q11EdgeS001G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P02.l.hi = N3.frac (1416802303259) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1416802303259 : Int) * 2199023255552 = (1416802303259 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P02LogValue.hi) = q11EdgeS001G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P02.a.lo = N3.frac (837968635373) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837968635373 : Int) * 549755813888 = (837968635373 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G010082P02AtanValue.lo = q11EdgeS001G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P02.a.hi = N3.frac (418984317687) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418984317687 : Int) * 274877906944 = (418984317687 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G010082P02AtanValue.hi = q11EdgeS001G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P02_exact : edge (q11EdgeS001G010082X - pinnedEdge 2) q11EdgeS001G010082Y = q11EdgeS001G010082P02 := by
  rw [q11EdgeS001G010082P02U_exact]
  exact q11EdgeS001G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
