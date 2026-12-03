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
def q11EdgeS004G023082P04U : Rat := ((470192369907880160251 : Rat) / 365191213166096245000)
def q11EdgeS004G023082P04LogArgument : Rat := ((307430236895940470458687284615381440383001 : Rat) / 133364622173725147400178332603100025000000)
def q11EdgeS004G023082P04AtanArgument : Rat := ((470192369907880160251 : Rat) / 293852636837500000000)
theorem q11EdgeS004G023082P04U_exact : q11EdgeS004G023082X - pinnedEdge 4 = q11EdgeS004G023082P04U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (24 : Int) * 365191213166096245000) * (365191213166096245000 : Int) = (470192369907880160251 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 4) = N3.frac (470192369907880160251) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P04U = N3.frac (470192369907880160251) (365191213166096245000) := rfl
  have hInt9 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (470192369907880160251 : Int) * 365191213166096245000 = (470192369907880160251 : Int) * 365191213166096245000 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 4) = q11EdgeS004G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P04LogArgument_exact : q11EdgeS004G023082P04U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P04LogArgument := by
  have hBridge1 : q11EdgeS004G023082P04U = N3.frac (470192369907880160251) (365191213166096245000) := rfl
  have hInt2 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (470192369907880160251 : Int) * (470192369907880160251 : Int) * (133364622173725147400178332603100025000000 : Int) = (221080864719588808457281034615381440383001 : Int) * 365191213166096245000 * 365191213166096245000 := rfl
  have hBridge6 : (q11EdgeS004G023082P04U * q11EdgeS004G023082P04U) = N3.frac (221080864719588808457281034615381440383001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04U ^ 2) = (q11EdgeS004G023082P04U * q11EdgeS004G023082P04U) := pow_two q11EdgeS004G023082P04U
  have hBridge8 : (q11EdgeS004G023082P04U ^ 2) = N3.frac (221080864719588808457281034615381440383001) (133364622173725147400178332603100025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((221080864719588808457281034615381440383001 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 133364622173725147400178332603100025000000) * (133364622173725147400178332603100025000000 : Int) = (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P04U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P04LogArgument = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := rfl
  have hInt23 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 = (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P04U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P04AtanArgument_exact : q11EdgeS004G023082P04U / q11EdgeS004G023082Y = q11EdgeS004G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P04U = N3.frac (470192369907880160251) (365191213166096245000) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (470192369907880160251 : Int) * 73038242633219249 * (293852636837500000000 : Int) = (470192369907880160251 : Int) * 365191213166096245000 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P04U / q11EdgeS004G023082Y) = N3.frac (470192369907880160251) (293852636837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P04AtanArgument = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hInt10 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (470192369907880160251 : Int) * 293852636837500000000 = (470192369907880160251 : Int) * 293852636837500000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P04U / q11EdgeS004G023082Y) = q11EdgeS004G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P04LogK : Int := 1
def q11EdgeS004G023082P04LogDown : Rat := ((1267289310641 : Rat) / 1099511627776)
def q11EdgeS004G023082P04LogUp : Rat := ((633644655321 : Rat) / 549755813888)
def q11EdgeS004G023082P04LogY : Rat := ((167777682865 : Rat) / 2366800938417)
theorem q11EdgeS004G023082P04LogK_exact : logRed q11EdgeS004G023082P04LogArgument = q11EdgeS004G023082P04LogK := by
  have hBridge1 : q11EdgeS004G023082P04LogArgument = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := rfl
  have hInt2 : (133364622173725147400178332603100025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22588320111225024736459914161384701382999 : Int) * 307430236895940470458687284615381440383001 + (52070275382547325670500337052085674094118 : Int) * 133364622173725147400178332603100025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P04LogArgument.num = (307430236895940470458687284615381440383001 : Int) ∧ q11EdgeS004G023082P04LogArgument.den = (133364622173725147400178332603100025000000 : Nat) := N3.canonical hInt2 (-22588320111225024736459914161384701382999) (52070275382547325670500337052085674094118) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 307430236895940470458687284615381440383001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (307430236895940470458687284615381440383001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 307430236895940470458687284615381440383001 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (307430236895940470458687284615381440383001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P04LogArgument / pow2z (1 : Int)) = N3.frac (307430236895940470458687284615381440383001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (307430236895940470458687284615381440383001 : Int) * 3 ≤ (4 : Int) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144626266701979767825364806978655878850997 rfl
  have hBridge42 : (q11EdgeS004G023082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (266729244347450294800356665206200050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266729244347450294800356665206200049999999 rfl
  have hInt45 : (2 : Int) * 266729244347450294800356665206200050000000 ≤ (307430236895940470458687284615381440383001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388832221992920821775348523433744221149003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 307430236895940470458687284615381440383001 : Int) - (Nat.log2 133364622173725147400178332603100025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G023082P04LogDown_exact : rdn (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK) = q11EdgeS004G023082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogArgument = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266729244347450294800356665206200050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (307430236895940470458687284615381440383001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK) = N3.frac (307430236895940470458687284615381440383001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (266729244347450294800356665206200050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267289310641 : Int) * 266729244347450294800356665206200050000000 ≤ (307430236895940470458687284615381440383001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141670216870272697516558119013198339835776 rfl
  have hInt18 : (307430236895940470458687284615381440383001 : Int) * 1099511627776 < ((1267289310641 : Int)+1) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125059027477177597283798546193001710164223 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK)) = N3.frac (1267289310641) 1099511627776 := root129_rdn_cert (1267289310641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P04LogDown = N3.frac (1267289310641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267289310641 : Int) * 1099511627776 = (1267289310641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK)) = q11EdgeS004G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P04LogUp_exact : rup (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK) = q11EdgeS004G023082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogArgument = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := rfl
  have hInt10 : (133364622173725147400178332603100025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266729244347450294800356665206200050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (307430236895940470458687284615381440383001 : Int) * 1 * (266729244347450294800356665206200050000000 : Int) = (307430236895940470458687284615381440383001 : Int) * 133364622173725147400178332603100025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK) = N3.frac (307430236895940470458687284615381440383001) (266729244347450294800356665206200050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (266729244347450294800356665206200050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267289310642 : Int)-1) * 266729244347450294800356665206200050000000 < (307430236895940470458687284615381440383001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141670216870272697516558119013198339835775 rfl
  have hInt18 : (307430236895940470458687284615381440383001 : Int) * 1099511627776 ≤ (1267289310642 : Int) * 266729244347450294800356665206200050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125059027477177597283798546193001710164224 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK)) = N3.frac (1267289310642) 1099511627776 := root129_rup_cert (1267289310642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P04LogUp = N3.frac (633644655321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267289310642 : Int) * 549755813888 = (633644655321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P04LogArgument / pow2z q11EdgeS004G023082P04LogK)) = q11EdgeS004G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P04LogY_exact : logCoordinate q11EdgeS004G023082P04LogDown = q11EdgeS004G023082P04LogY := by
  have hBridge1 : q11EdgeS004G023082P04LogDown = N3.frac (1267289310641) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1267289310641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (167777682865 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P04LogDown - (1 : Rat)) = N3.frac (167777682865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1267289310641 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2366800938417 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P04LogDown + (1 : Rat)) = N3.frac (2366800938417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167777682865 : Int) * 1099511627776 * (2366800938417 : Int) = (167777682865 : Int) * 1099511627776 * (2366800938417 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P04LogDown - (1 : Rat)) / (q11EdgeS004G023082P04LogDown + (1 : Rat))) = N3.frac (167777682865) (2366800938417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P04LogDown = ((q11EdgeS004G023082P04LogDown - (1 : Rat)) / (q11EdgeS004G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P04LogDown = N3.frac (167777682865) (2366800938417) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt23 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167777682865 : Int) * 2366800938417 = (167777682865 : Int) * 2366800938417 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P04LogDown = q11EdgeS004G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P04LogH0 : Rat := ((15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124 : Rat) / 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799)
def q11EdgeS004G023082P04LogH1 : Rat := ((938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277 : Rat) / 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191)
def q11EdgeS004G023082P04LogH2 : Rat := ((503106005352026033784995560175458563406788393583186696911246204339859437344 : Rat) / 2506497998443154344977442767597626016567845157336363244002414751420542788595)
def q11EdgeS004G023082P04LogH3 : Rat := ((12834439215986666841067970566339526184857258314453 : Rat) / 89489873094628152995896386503084015607374200116471)
def q11EdgeS004G023082P04LogH4 : Rat := ((763858736553277120032084 : Rat) / 6846579278111945565680531)
def q11EdgeS004G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P04LogP1 : Rat := ((28149350867548514608225 : Rat) / 5601746682091591826465889)
def q11EdgeS004G023082P04LogP2 : Rat := ((792385954264354312014502006437586225237650625 : Rat) / 31379565890324157544015616046535953524663680560321)
def q11EdgeS004G023082P04LogP3 : Rat := ((22305150249104559671366915645024331369360306938137728415091301390625 : Rat) / 175780379111597837180236246039314032330731998046965733994974541008713390369)
def q11EdgeS004G023082P04LogP4 : Rat := ((627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625 : Rat) / 984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041)
def q11EdgeS004G023082P04LogP5 : Rat := ((17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625 : Rat) / 5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449)
def q11EdgeS004G023082P04LogP6 : Rat := ((497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625 : Rat) / 30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161)
theorem q11EdgeS004G023082P04LogH6_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 6 0 = q11EdgeS004G023082P04LogH6 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P04LogH5_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 5 1 = q11EdgeS004G023082P04LogH5 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5601746682091591826465889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH6)) = q11EdgeS004G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 5 0 q11EdgeS004G023082P04LogH6 q11EdgeS004G023082P04LogH5 q11EdgeS004G023082P04LogH6_exact hBridge32
theorem q11EdgeS004G023082P04LogH4_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 4 2 = q11EdgeS004G023082P04LogH4 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH4 = N3.frac (763858736553277120032084) (6846579278111945565680531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61619213503007510091124779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (1 : Int) * (61619213503007510091124779 : Int) = (28149350867548514608225 : Int) * 5601746682091591826465889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH5) = N3.frac (28149350867548514608225) (61619213503007510091124779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61619213503007510091124779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6846579278111945565680531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61619213503007510091124779 + (28149350867548514608225 : Int) * 9) * (6846579278111945565680531 : Int) = (763858736553277120032084 : Int) * 9 * 61619213503007510091124779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH5)) = N3.frac (763858736553277120032084) (6846579278111945565680531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6846579278111945565680531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6846579278111945565680531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (763858736553277120032084 : Int) * 6846579278111945565680531 = (763858736553277120032084 : Int) * 6846579278111945565680531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH5)) = q11EdgeS004G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 4 1 q11EdgeS004G023082P04LogH5 q11EdgeS004G023082P04LogH4 q11EdgeS004G023082P04LogH5_exact hBridge32
theorem q11EdgeS004G023082P04LogH3_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 3 3 = q11EdgeS004G023082P04LogH3 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH3 = N3.frac (12834439215986666841067970566339526184857258314453) (89489873094628152995896386503084015607374200116471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH4 = N3.frac (763858736553277120032084) (6846579278111945565680531) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6846579278111945565680531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12784267584946878999413769500440573658196314302353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (763858736553277120032084 : Int) * (12784267584946878999413769500440573658196314302353 : Int) = (7167375862826834522028723699850360951563430300 : Int) * 5601746682091591826465889 * 6846579278111945565680531 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH4) = N3.frac (7167375862826834522028723699850360951563430300) (12784267584946878999413769500440573658196314302353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12784267584946878999413769500440573658196314302353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89489873094628152995896386503084015607374200116471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12784267584946878999413769500440573658196314302353 + (7167375862826834522028723699850360951563430300 : Int) * 7) * (89489873094628152995896386503084015607374200116471 : Int) = (12834439215986666841067970566339526184857258314453 : Int) * 7 * 12784267584946878999413769500440573658196314302353 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH4)) = N3.frac (12834439215986666841067970566339526184857258314453) (89489873094628152995896386503084015607374200116471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89489873094628152995896386503084015607374200116471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89489873094628152995896386503084015607374200116471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12834439215986666841067970566339526184857258314453 : Int) * 89489873094628152995896386503084015607374200116471 = (12834439215986666841067970566339526184857258314453 : Int) * 89489873094628152995896386503084015607374200116471 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH4)) = q11EdgeS004G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 3 2 q11EdgeS004G023082P04LogH4 q11EdgeS004G023082P04LogH3 q11EdgeS004G023082P04LogH4_exact hBridge32
theorem q11EdgeS004G023082P04LogH2_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 2 4 = q11EdgeS004G023082P04LogH2 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH2 = N3.frac (503106005352026033784995560175458563406788393583186696911246204339859437344) (2506497998443154344977442767597626016567845157336363244002414751420542788595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH3 = N3.frac (12834439215986666841067970566339526184857258314453) (89489873094628152995896386503084015607374200116471) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89489873094628152995896386503084015607374200116471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (501299599688630868995488553519525203313569031467272648800482950284108557719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (12834439215986666841067970566339526184857258314453 : Int) * (501299599688630868995488553519525203313569031467272648800482950284108557719 : Int) = (361281132679032957901401331186672018643872423182809622152650811150175925 : Int) * 5601746682091591826465889 * 89489873094628152995896386503084015607374200116471 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH3) = N3.frac (361281132679032957901401331186672018643872423182809622152650811150175925) (501299599688630868995488553519525203313569031467272648800482950284108557719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501299599688630868995488553519525203313569031467272648800482950284108557719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2506497998443154344977442767597626016567845157336363244002414751420542788595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 501299599688630868995488553519525203313569031467272648800482950284108557719 + (361281132679032957901401331186672018643872423182809622152650811150175925 : Int) * 5) * (2506497998443154344977442767597626016567845157336363244002414751420542788595 : Int) = (503106005352026033784995560175458563406788393583186696911246204339859437344 : Int) * 5 * 501299599688630868995488553519525203313569031467272648800482950284108557719 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH3)) = N3.frac (503106005352026033784995560175458563406788393583186696911246204339859437344) (2506497998443154344977442767597626016567845157336363244002414751420542788595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2506497998443154344977442767597626016567845157336363244002414751420542788595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2506497998443154344977442767597626016567845157336363244002414751420542788595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503106005352026033784995560175458563406788393583186696911246204339859437344 : Int) * 2506497998443154344977442767597626016567845157336363244002414751420542788595 = (503106005352026033784995560175458563406788393583186696911246204339859437344 : Int) * 2506497998443154344977442767597626016567845157336363244002414751420542788595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH3)) = q11EdgeS004G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 2 3 q11EdgeS004G023082P04LogH3 q11EdgeS004G023082P04LogH2 q11EdgeS004G023082P04LogH3_exact hBridge32
theorem q11EdgeS004G023082P04LogH1_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 1 5 = q11EdgeS004G023082P04LogH1 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH1 = N3.frac (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277) (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH2 = N3.frac (503106005352026033784995560175458563406788393583186696911246204339859437344) (2506497998443154344977442767597626016567845157336363244002414751420542788595) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2506497998443154344977442767597626016567845157336363244002414751420542788595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (503106005352026033784995560175458563406788393583186696911246204339859437344 : Int) * (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) = (2832421493644984333550709475309554527506091881352641908066642663837597088925490974254862618910880 : Int) * 5601746682091591826465889 * 2506497998443154344977442767597626016567845157336363244002414751420542788595 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH2) = N3.frac (2832421493644984333550709475309554527506091881352641908066642663837597088925490974254862618910880) (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 + (2832421493644984333550709475309554527506091881352641908066642663837597088925490974254862618910880 : Int) * 3) * (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) = (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277 : Int) * 3 * 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH2)) = N3.frac (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277) (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277 : Int) * 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 = (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277 : Int) * 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH2)) = q11EdgeS004G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 1 4 q11EdgeS004G023082P04LogH2 q11EdgeS004G023082P04LogH1 q11EdgeS004G023082P04LogH2_exact hBridge32
theorem q11EdgeS004G023082P04LogH0_exact : hsum (q11EdgeS004G023082P04LogY ^ 2) 0 6 = q11EdgeS004G023082P04LogH0 := by
  have hBridge1 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt2 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge6 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge8 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P04LogH0 = N3.frac (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124) (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P04LogH1 = N3.frac (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277) (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191) := rfl
  have hInt19 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28149350867548514608225 : Int) * (938883544590188700820335836001169507588023403326325064449116966129279330657462378029795748199293277 : Int) * (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) = (26428962320436852804760310849779978938633999010336639958652251902450944028651420517770080904364380157907527260055531403325 : Int) * 5601746682091591826465889 * 2808153369289631149460355379577579859181551934334917267623150970396325200705610661166622656741147191 := rfl
  have hBridge23 : ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH1) = N3.frac (26428962320436852804760310849779978938633999010336639958652251902450944028651420517770080904364380157907527260055531403325) (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 + (26428962320436852804760310849779978938633999010336639958652251902450944028651420517770080904364380157907527260055531403325 : Int) * 1) * (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) = (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124 : Int) * 1 * 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH1)) = N3.frac (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124) (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124 : Int) * 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 = (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124 : Int) * 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P04LogY ^ 2) * q11EdgeS004G023082P04LogH1)) = q11EdgeS004G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 0 5 q11EdgeS004G023082P04LogH1 q11EdgeS004G023082P04LogH0 q11EdgeS004G023082P04LogH1_exact hBridge32
theorem q11EdgeS004G023082P04LogP0_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P04LogP0 := by
  have hBridge1 : q11EdgeS004G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P04LogP1_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P04LogP1 := by
  have hBridge1 : q11EdgeS004G023082P04LogP1 = N3.frac (28149350867548514608225) (5601746682091591826465889) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28149350867548514608225 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 1 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP0 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28149350867548514608225 : Int) * 5601746682091591826465889 = (28149350867548514608225 : Int) * 5601746682091591826465889 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP0 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 0 q11EdgeS004G023082P04LogP0 q11EdgeS004G023082P04LogP1 q11EdgeS004G023082P04LogP0_exact hBridge19
theorem q11EdgeS004G023082P04LogP2_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P04LogP2 := by
  have hBridge1 : q11EdgeS004G023082P04LogP2 = N3.frac (792385954264354312014502006437586225237650625) (31379565890324157544015616046535953524663680560321) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP1 = N3.frac (28149350867548514608225) (5601746682091591826465889) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31379565890324157544015616046535953524663680560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28149350867548514608225 : Int) * (28149350867548514608225 : Int) * (31379565890324157544015616046535953524663680560321 : Int) = (792385954264354312014502006437586225237650625 : Int) * 5601746682091591826465889 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP1 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (792385954264354312014502006437586225237650625) (31379565890324157544015616046535953524663680560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31379565890324157544015616046535953524663680560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31379565890324157544015616046535953524663680560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (792385954264354312014502006437586225237650625 : Int) * 31379565890324157544015616046535953524663680560321 = (792385954264354312014502006437586225237650625 : Int) * 31379565890324157544015616046535953524663680560321 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP1 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 1 q11EdgeS004G023082P04LogP1 q11EdgeS004G023082P04LogP2 q11EdgeS004G023082P04LogP1_exact hBridge19
theorem q11EdgeS004G023082P04LogP3_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P04LogP3 := by
  have hBridge1 : q11EdgeS004G023082P04LogP3 = N3.frac (22305150249104559671366915645024331369360306938137728415091301390625) (175780379111597837180236246039314032330731998046965733994974541008713390369) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP2 = N3.frac (792385954264354312014502006437586225237650625) (31379565890324157544015616046535953524663680560321) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (31379565890324157544015616046535953524663680560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175780379111597837180236246039314032330731998046965733994974541008713390369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (792385954264354312014502006437586225237650625 : Int) * (28149350867548514608225 : Int) * (175780379111597837180236246039314032330731998046965733994974541008713390369 : Int) = (22305150249104559671366915645024331369360306938137728415091301390625 : Int) * 31379565890324157544015616046535953524663680560321 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP2 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (22305150249104559671366915645024331369360306938137728415091301390625) (175780379111597837180236246039314032330731998046965733994974541008713390369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175780379111597837180236246039314032330731998046965733994974541008713390369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175780379111597837180236246039314032330731998046965733994974541008713390369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22305150249104559671366915645024331369360306938137728415091301390625 : Int) * 175780379111597837180236246039314032330731998046965733994974541008713390369 = (22305150249104559671366915645024331369360306938137728415091301390625 : Int) * 175780379111597837180236246039314032330731998046965733994974541008713390369 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP2 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 2 q11EdgeS004G023082P04LogP2 q11EdgeS004G023082P04LogP3 q11EdgeS004G023082P04LogP2_exact hBridge19
theorem q11EdgeS004G023082P04LogP4_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P04LogP4 := by
  have hBridge1 : q11EdgeS004G023082P04LogP4 = N3.frac (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625) (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP3 = N3.frac (22305150249104559671366915645024331369360306938137728415091301390625) (175780379111597837180236246039314032330731998046965733994974541008713390369) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (175780379111597837180236246039314032330731998046965733994974541008713390369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22305150249104559671366915645024331369360306938137728415091301390625 : Int) * (28149350867548514608225 : Int) * (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 : Int) = (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625 : Int) * 175780379111597837180236246039314032330731998046965733994974541008713390369 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP3 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625) (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625 : Int) * 984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 = (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625 : Int) * 984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP3 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 3 q11EdgeS004G023082P04LogP3 q11EdgeS004G023082P04LogP4 q11EdgeS004G023082P04LogP3_exact hBridge19
theorem q11EdgeS004G023082P04LogP5_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P04LogP5 := by
  have hBridge1 : q11EdgeS004G023082P04LogP5 = N3.frac (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625) (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP4 = N3.frac (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625) (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (627875500515431403509132870692582484953454997636110627255799226097043404781759069562890625 : Int) * (28149350867548514608225 : Int) * (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 : Int) = (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625 : Int) * 984677155465195338122462275955774755816907821130425535400325664944165979468201140928555996519623041 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP4 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625) (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625 : Int) * 5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 = (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625 : Int) * 5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP4 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 4 q11EdgeS004G023082P04LogP4 q11EdgeS004G023082P04LogP5 q11EdgeS004G023082P04LogP4_exact hBridge19
theorem q11EdgeS004G023082P04LogP6_exact : (q11EdgeS004G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P04LogP6 := by
  have hBridge1 : q11EdgeS004G023082P04LogP6 = N3.frac (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625) (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161) := rfl
  have hBridge2 : q11EdgeS004G023082P04LogP5 = N3.frac (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625) (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449) := rfl
  have hBridge3 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hInt4 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge8 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge10 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge9.trans hBridge8
  have hInt11 : (5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17674287765146516809428133857911119570070964358501274961239485297734711511891919569589955193537551348170400390625 : Int) * (28149350867548514608225 : Int) * (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 : Int) = (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625 : Int) * 5515911988558544530957664539753277739490164718929945386400648262143401781652298539526896547996392458423045905819393524948449 * 5601746682091591826465889 := rfl
  have hBridge15 : (q11EdgeS004G023082P04LogP5 * (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625) (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625 : Int) * 30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 = (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625 : Int) * 30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 := rfl
  have hBridge19 : (q11EdgeS004G023082P04LogP5 * (q11EdgeS004G023082P04LogY ^ 2)) = q11EdgeS004G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04LogY ^ 2) 5 q11EdgeS004G023082P04LogP5 q11EdgeS004G023082P04LogP6 q11EdgeS004G023082P04LogP5_exact hBridge19
def q11EdgeS004G023082P04LogPositive : QI := ⟨((459134776037 : Rat) / 549755813888), ((918269552075 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P04LogPositive_exact : logPos q11EdgeS004G023082P04LogArgument q11EdgeS004G023082P04LogK = q11EdgeS004G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P04LogArgument q11EdgeS004G023082P04LogK q11EdgeS004G023082P04LogDown q11EdgeS004G023082P04LogUp q11EdgeS004G023082P04LogY q11EdgeS004G023082P04LogH0 q11EdgeS004G023082P04LogP6 q11EdgeS004G023082P04LogPositive
    q11EdgeS004G023082P04LogDown_exact q11EdgeS004G023082P04LogUp_exact q11EdgeS004G023082P04LogY_exact q11EdgeS004G023082P04LogH0_exact q11EdgeS004G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04LogDown = N3.frac (1267289310641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P04LogUp = N3.frac (633644655321) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P04LogY = N3.frac (167777682865) (2366800938417) := rfl
  have hBridge7 : q11EdgeS004G023082P04LogH0 = N3.frac (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124) (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799) := rfl
  have hBridge8 : q11EdgeS004G023082P04LogP6 = N3.frac (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625) (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1267289310641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267289310640 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2366800938417 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2366800938416 rfl
  have hInt15 : (0 : Int) * 2366800938417 ≤ (167777682865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167777682865 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167777682865 : Int) * (15756992781542952737387729553849868347114288938180921630804945443941041210222243551761141717782965094919927332744992621071124 : Int) * (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) = (2643671737807807749749122117628211151364142907380096259366610751367166647926563374796172047356511648594840190602134701894836159081090260 : Int) * 2366800938417 * 15730563819222515884582969243000088368175654939170584990846293192038590266193592131243371636878600714762019805484937089667799 := rfl
  have hBridge21 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0) = N3.frac (2643671737807807749749122117628211151364142907380096259366610751367166647926563374796172047356511648594840190602134701894836159081090260) (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2643671737807807749749122117628211151364142907380096259366610751367166647926563374796172047356511648594840190602134701894836159081090260 : Int) * (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) = (5287343475615615499498244235256422302728285814760192518733221502734333295853126749592344094713023297189680381204269403789672318162180520 : Int) * 1 * 37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) = N3.frac (5287343475615615499498244235256422302728285814760192518733221502734333295853126749592344094713023297189680381204269403789672318162180520) (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73131170805588932248839604402594592353585307378133370323838486122998945699716074245441034303678548886028905603489814974541513822049313113954364770818046354737137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167777682865 : Int) * (497519727635129200360661166064829278308082743384352568601323362143949632971757289711460065752954268736556033129144490162680058837890625 : Int) * (73131170805588932248839604402594592353585307378133370323838486122998945699716074245441034303678548886028905603489814974541513822049313113954364770818046354737137 : Int) = (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 2366800938417 * 30898741680617061242698514539962258452688278258305455467131943139869131406601904282703153220480654547166852887786559310690335119975114429722581956161 := rfl
  have hBridge31 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) = N3.frac (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625) (73131170805588932248839604402594592353585307378133370323838486122998945699716074245441034303678548886028905603489814974541513822049313113954364770818046354737137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2366800938417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (167777682865 : Int) * (167777682865 : Int) * (5601746682091591826465889 : Int) = (28149350867548514608225 : Int) * 2366800938417 * 2366800938417 := rfl
  have hBridge36 : (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) = N3.frac (28149350867548514608225) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082P04LogY ^ 2) = (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogY) := pow_two q11EdgeS004G023082P04LogY
  have hBridge38 : (q11EdgeS004G023082P04LogY ^ 2) = N3.frac (28149350867548514608225) (5601746682091591826465889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5601746682091591826465889 - (28149350867548514608225 : Int) * 1) * (5601746682091591826465889 : Int) = (5573597331224043311857664 : Int) * 1 * 5601746682091591826465889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2)) = N3.frac (5573597331224043311857664) (5601746682091591826465889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73131170805588932248839604402594592353585307378133370323838486122998945699716074245441034303678548886028905603489814974541513822049313113954364770818046354737137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5601746682091591826465889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72763679181424217086005724179496945321794492312926623077627858225142428936253245566068834077425922087965934132243360818949571522901941332378322211254425681395712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5573597331224043311857664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 5601746682091591826465889 * (72763679181424217086005724179496945321794492312926623077627858225142428936253245566068834077425922087965934132243360818949571522901941332378322211254425681395712 : Int) = (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 73131170805588932248839604402594592353585307378133370323838486122998945699716074245441034303678548886028905603489814974541513822049313113954364770818046354737137 * (5573597331224043311857664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))) = N3.frac (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625) (72763679181424217086005724179496945321794492312926623077627858225142428936253245566068834077425922087965934132243360818949571522901941332378322211254425681395712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72763679181424217086005724179496945321794492312926623077627858225142428936253245566068834077425922087965934132243360818949571522901941332378322211254425681395712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * (36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 : Int) = (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 1 * 72763679181424217086005724179496945321794492312926623077627858225142428936253245566068834077425922087965934132243360818949571522901941332378322211254425681395712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2)))) = N3.frac (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625) (36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G023082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G023082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((633644655321 : Int) * 1099511627776 - (1267289310641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267289310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1267289310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1267289310641 : Int) = (1 : Int) * 1099511627776 * (1267289310641 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) / q11EdgeS004G023082P04LogDown) = N3.frac (1) (1267289310641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5287343475615615499498244235256422302728285814760192518733221502734333295853126749592344094713023297189680381204269403789672318162180520 : Int) * 36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 - (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183) * (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) = (397838567046900275588831001277422401648079579395014963544641129184738262223676720593505900803199181513211680967741422259182045507228420786955030406987162420993155 : Int) * 37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 * 36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) = N3.frac (397838567046900275588831001277422401648079579395014963544641129184738262223676720593505900803199181513211680967741422259182045507228420786955030406987162420993155) (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((397838567046900275588831001277422401648079579395014963544641129184738262223676720593505900803199181513211680967741422259182045507228420786955030406987162420993155 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) * (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Int) = (1115618811278412251491814949269356980917681676910612369155049234573400111586975835062065501918894941320593037133811109547537678071899337277588135310825337775004542681559873164127 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogK : Rat) * L2.lo)) = N3.frac (1115618811278412251491814949269356980917681676910612369155049234573400111586975835062065501918894941320593037133811109547537678071899337277588135310825337775004542681559873164127) (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5287343475615615499498244235256422302728285814760192518733221502734333295853126749592344094713023297189680381204269403789672318162180520 : Int) * 36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 + (83472707082247883411412052741746026686340330285719082058140987673103127999268642054961274268011208736929882358644037859276247170163153726806640625 : Int) * 37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183) * (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) = (397838567046913130385721667451467759104201808283124659955505129923375215935778378475217788174075645549448954693886909461065276689058749329019235532661090643649405 : Int) * 37231113209164358138966660467028857258212066308322521607977862081922853835304755686818959015175353536404595420452088907583955547986934183 * 36381839590712108543002862089748472660897246156463311538813929112571214468126622783034417038712961043982967066121680409474785761450970666189161105627212840697856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) = N3.frac (397838567046913130385721667451467759104201808283124659955505129923375215935778378475217788174075645549448954693886909461065276689058749329019235532661090643649405) (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267289310641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((397838567046913130385721667451467759104201808283124659955505129923375215935778378475217788174075645549448954693886909461065276689058749329019235532661090643649405 : Int) * 1267289310641 + (1 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) * (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) = (397838567049123676647701792734685022314895479073131122629488809636151404228393619440581396027357054100135391967942888179469748224474993193200424297171716403667837 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 * 1267289310641 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) / q11EdgeS004G023082P04LogDown)) = N3.frac (397838567049123676647701792734685022314895479073131122629488809636151404228393619440581396027357054100135391967942888179469748224474993193200424297171716403667837) (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((397838567049123676647701792734685022314895479073131122629488809636151404228393619440581396027357054100135391967942888179469748224474993193200424297171716403667837 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912) * (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Int) = (1115618811279472451735608528898180954108288328244910880412095346827285770324733313484584937199791901837149472295488643613105834877575769790717823761551026100872790383745167977633 : Int) * 2801401648484832357811220380910632394889087954047674988488672541667983514045749954293650111980898000386688464091369391529558503631724741296565405133295388733734912 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) / q11EdgeS004G023082P04LogDown)) + ((q11EdgeS004G023082P04LogK : Rat) * L2.hi)) = N3.frac (1115618811279472451735608528898180954108288328244910880412095346827285770324733313484584937199791901837149472295488643613105834877575769790717823761551026100872790383745167977633) (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (918269552074 : Int) * 1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 ≤ (1115618811278412251491814949269356980917681676910612369155049234573400111586975835062065501918894941320593037133811109547537678071899337277588135310825337775004542681559873164127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41020126193415437142474678780757174049676237815371244611165086558213510239894500491037453699222173364908693508215001115018874591331076834621389094539070652364161493377379991552 rfl
  have hInt114 : (1115618811278412251491814949269356980917681676910612369155049234573400111586975835062065501918894941320593037133811109547537678071899337277588135310825337775004542681559873164127 : Int) * 1099511627776 < ((918269552074 : Int)+1) * 1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294792274855641740311148320844750368984442392616602684073390225440145938214843140983519522610028658423482641069044726138684482929594798493712181926204961603635838506622620008447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogK : Rat) * L2.lo))) = N3.frac (918269552074) 1099511627776 := root129_rdn_cert (918269552074 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((918269552075 : Int)-1) * 1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 < (1115618811279472451735608528898180954108288328244910880412095346827285770324733313484584937199791901837149472295488643613105834877575769790717823761551026100872790383745167977633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206722622015406216168595330156460695556714689143602078373405906291976122501435481186338308588989996148775908750750204796325703863165317483770528727976430194889334261809789534207 rfl
  have hInt118 : (1115618811279472451735608528898180954108288328244910880412095346827285770324733313484584937199791901837149472295488643613105834877575769790717823761551026100872790383745167977633 : Int) * 1099511627776 ≤ (918269552075 : Int) * 1335812401049057177453622999625507543034118630431973928684555311998359448454737641474556976309250831788391334577259727253703357520925875328333571020744032256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129089779033650961285027669469046847477403941288371850311149405706383325953302160288218667720260835639615425826509522457377653657760557844563042292767602061110665738190210465792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) / q11EdgeS004G023082P04LogDown)) + ((q11EdgeS004G023082P04LogK : Rat) * L2.hi))) = N3.frac (918269552075) 1099511627776 := root129_rup_cert (918269552075 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082P04LogPositive.lo = N3.frac (459134776037) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G023082P04LogPositive.hi = N3.frac (918269552075) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (918269552074 : Int) * 549755813888 = (459134776037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogK : Rat) * L2.lo))) = q11EdgeS004G023082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (918269552075 : Int) * 1099511627776 = (918269552075 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P04LogY * q11EdgeS004G023082P04LogP6) / ((1 : Rat) - (q11EdgeS004G023082P04LogY ^ 2))))) + ((q11EdgeS004G023082P04LogUp - q11EdgeS004G023082P04LogDown) / q11EdgeS004G023082P04LogDown)) + ((q11EdgeS004G023082P04LogK : Rat) * L2.hi))) = q11EdgeS004G023082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082P04LogValue : QI := ⟨((459134776037 : Rat) / 549755813888), ((918269552075 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P04LogValue_exact : logI q11EdgeS004G023082P04LogArgument = q11EdgeS004G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P04LogArgument q11EdgeS004G023082P04LogK q11EdgeS004G023082P04LogPositive q11EdgeS004G023082P04LogValue q11EdgeS004G023082P04LogK_exact q11EdgeS004G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04LogArgument = N3.frac (307430236895940470458687284615381440383001) (133364622173725147400178332603100025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (133364622173725147400178332603100025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133364622173725147400178332603100024999999 rfl
  have hInt7 : (0 : Int) * 133364622173725147400178332603100025000000 < (307430236895940470458687284615381440383001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307430236895940470458687284615381440383000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P04LogPositive.lo = N3.frac (459134776037) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P04LogPositive.hi = N3.frac (918269552075) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082P04LogValue.lo = N3.frac (459134776037) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P04LogValue.hi = N3.frac (918269552075) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (459134776037 : Int) * 549755813888 = (459134776037 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P04LogPositive.lo = q11EdgeS004G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (918269552075 : Int) * 1099511627776 = (918269552075 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082P04LogPositive.hi = q11EdgeS004G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P04AtanMagnitude : Rat := ((470192369907880160251 : Rat) / 293852636837500000000)
def q11EdgeS004G023082P04AtanReduced : Rat := ((293852636837500000000 : Rat) / 470192369907880160251)
def q11EdgeS004G023082P04AtanRatio : Rat := ((117512903767119839749 : Rat) / 1234237376653260320502)
def q11EdgeS004G023082P04AtanDown : Rat := ((104685538251 : Rat) / 1099511627776)
def q11EdgeS004G023082P04AtanUp : Rat := ((26171384563 : Rat) / 274877906944)
def q11EdgeS004G023082P04AtanIndex : Nat := 2
theorem q11EdgeS004G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P04AtanArgument = q11EdgeS004G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P04AtanArgument = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (0 : Int) * 293852636837500000000 ≤ (470192369907880160251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470192369907880160251 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P04AtanMagnitude = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (470192369907880160251 : Int) * 293852636837500000000 = (470192369907880160251 : Int) * 293852636837500000000 := rfl
  have hBridge11 : q11EdgeS004G023082P04AtanArgument = q11EdgeS004G023082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P04AtanMagnitude = q11EdgeS004G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P04AtanMagnitude = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt5 : (1 : Int) * 293852636837500000000 < (470192369907880160251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176339733070380160250 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (293852636837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 293852636837500000000 * (470192369907880160251 : Int) = (293852636837500000000 : Int) * 1 * (470192369907880160251 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P04AtanMagnitude) = N3.frac (293852636837500000000) (470192369907880160251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P04AtanReduced = N3.frac (293852636837500000000) (470192369907880160251) := rfl
  have hInt14 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (293852636837500000000 : Int) * 470192369907880160251 = (293852636837500000000 : Int) * 470192369907880160251 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P04AtanMagnitude) = q11EdgeS004G023082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P04AtanIndex_exact : atIdx q11EdgeS004G023082P04AtanReduced = q11EdgeS004G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P04AtanReduced = N3.frac (293852636837500000000) (470192369907880160251) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (470192369907880160251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470192369907880160250 rfl
  have hInt12 : (1 : Int) * 470192369907880160251 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1880628724792119839749 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (470192369907880160251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470192369907880160250 rfl
  have hInt24 : (3 : Int) * 470192369907880160251 ≤ (293852636837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 940243984976359519247 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (470192369907880160251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470192369907880160250 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (293852636837500000000 : Int) * 8 < (5 : Int) * 470192369907880160251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140754839400801254 rfl
  have hBridge37 : q11EdgeS004G023082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082P04AtanIndex]
theorem q11EdgeS004G023082P04AtanRatio_exact : (q11EdgeS004G023082P04AtanReduced - (q11EdgeS004G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P04AtanReduced * ((q11EdgeS004G023082P04AtanIndex : Rat) / 4)) = q11EdgeS004G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P04AtanReduced = N3.frac (293852636837500000000) (470192369907880160251) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (940384739815760320502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((293852636837500000000 : Int) * 2 - (1 : Int) * 470192369907880160251) * (940384739815760320502 : Int) = (117512903767119839749 : Int) * 470192369907880160251 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082P04AtanReduced - ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (117512903767119839749) (940384739815760320502) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293852636837500000000 : Int) * (1 : Int) * (470192369907880160251 : Int) = (146926318418750000000 : Int) * 470192369907880160251 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082P04AtanReduced * ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (146926318418750000000) (470192369907880160251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 470192369907880160251 + (146926318418750000000 : Int) * 1) * (470192369907880160251 : Int) = (617118688326630160251 : Int) * 1 * 470192369907880160251 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P04AtanReduced * ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (617118688326630160251) (470192369907880160251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (940384739815760320502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (470192369907880160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1234237376653260320502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (617118688326630160251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117512903767119839749 : Int) * 470192369907880160251 * (1234237376653260320502 : Int) = (117512903767119839749 : Int) * 940384739815760320502 * (617118688326630160251 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P04AtanReduced - ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P04AtanReduced * ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117512903767119839749) (1234237376653260320502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P04AtanRatio = N3.frac (117512903767119839749) (1234237376653260320502) := rfl
  have hInt35 : (1234237376653260320502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1234237376653260320502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117512903767119839749 : Int) * 1234237376653260320502 = (117512903767119839749 : Int) * 1234237376653260320502 := rfl
  have hBridge38 : ((q11EdgeS004G023082P04AtanReduced - ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P04AtanReduced * ((q11EdgeS004G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P04AtanDown_exact : rdn q11EdgeS004G023082P04AtanRatio = q11EdgeS004G023082P04AtanDown := by
  have hBridge1 : q11EdgeS004G023082P04AtanRatio = N3.frac (117512903767119839749) (1234237376653260320502) := rfl
  have hInt2 : 0 < (1234237376653260320502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104685538251 : Int) * 1234237376653260320502 ≤ (117512903767119839749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1221599783914616746222 rfl
  have hInt4 : (117512903767119839749 : Int) * 1099511627776 < ((104685538251 : Int)+1) * 1234237376653260320502 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12637592738643574279 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P04AtanRatio) = N3.frac (104685538251) 1099511627776 := root129_rdn_cert (104685538251 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104685538251 : Int) * 1099511627776 = (104685538251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P04AtanRatio) = q11EdgeS004G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P04AtanUp_exact : rup q11EdgeS004G023082P04AtanRatio = q11EdgeS004G023082P04AtanUp := by
  have hBridge1 : q11EdgeS004G023082P04AtanRatio = N3.frac (117512903767119839749) (1234237376653260320502) := rfl
  have hInt2 : 0 < (1234237376653260320502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104685538252 : Int)-1) * 1234237376653260320502 < (117512903767119839749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1221599783914616746221 rfl
  have hInt4 : (117512903767119839749 : Int) * 1099511627776 ≤ (104685538252 : Int) * 1234237376653260320502 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12637592738643574280 rfl
  have hBridge5 : (rup q11EdgeS004G023082P04AtanRatio) = N3.frac (104685538252) 1099511627776 := root129_rup_cert (104685538252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P04AtanUp = N3.frac (26171384563) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104685538252 : Int) * 274877906944 = (26171384563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P04AtanRatio) = q11EdgeS004G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P04AtanH0 : Rat := ((141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G023082P04AtanH1 : Rat := ((116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G023082P04AtanH2 : Rat := ((19310353026276711388224520330407061015146320542974792824410660495018981811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G023082P04AtanH3 : Rat := ((15964008789655406247411548141779766657769902685015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G023082P04AtanH4 : Rat := ((13199552458490806664516927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P04AtanP1 : Rat := ((10959061918901584139001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P04AtanP2 : Rat := ((120101038142318871532010209287534174489278001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P04AtanP3 : Rat := ((1316194713526033400285856222882007038120256952423544923437715417001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P04AtanP4 : Rat := ((14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P04AtanP5 : Rat := ((158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P04AtanP6 : Rat := ((1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P04AtanH6_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 6 0 = q11EdgeS004G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P04AtanH5_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 5 1 = q11EdgeS004G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10959061918901584139001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH6)) = q11EdgeS004G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 5 0 q11EdgeS004G023082P04AtanH6 q11EdgeS004G023082P04AtanH5 q11EdgeS004G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7dda1f44fae4c3e7 : q11EdgeS004G023082P04AtanH4 = N3.frac (13199552458490806664516927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanH4_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 4 2 = q11EdgeS004G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH4 = N3.frac (13199552458490806664516927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7dda1f44fae4c3e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10959061918901584139001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10959061918901584139001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH5) = N3.frac (-10959061918901584139001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10959061918901584139001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199552458490806664516927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH5)) = N3.frac (13199552458490806664516927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199552458490806664516927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199552458490806664516927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH5)) = q11EdgeS004G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 4 1 q11EdgeS004G023082P04AtanH5 q11EdgeS004G023082P04AtanH4 q11EdgeS004G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a057a8ed612b999c : q11EdgeS004G023082P04AtanH3 = N3.frac (15964008789655406247411548141779766657769902685015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanH3_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 3 3 = q11EdgeS004G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH3 = N3.frac (15964008789655406247411548141779766657769902685015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a057a8ed612b999c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH4 = N3.frac (13199552458490806664516927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7dda1f44fae4c3e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10959061918901584139001 : Int) * (13199552458490806664516927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16072745854932264689855002585620936920765041103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH4) = N3.frac (-16072745854932264689855002585620936920765041103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16072745854932264689855002585620936920765041103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15964008789655406247411548141779766657769902685015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH4)) = N3.frac (15964008789655406247411548141779766657769902685015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15964008789655406247411548141779766657769902685015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15964008789655406247411548141779766657769902685015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH4)) = q11EdgeS004G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 3 2 q11EdgeS004G023082P04AtanH4 q11EdgeS004G023082P04AtanH3 q11EdgeS004G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f244d456699a1ac0 : q11EdgeS004G023082P04AtanH2 = N3.frac (19310353026276711388224520330407061015146320542974792824410660495018981811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanH2_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 2 4 = q11EdgeS004G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH2 = N3.frac (19310353026276711388224520330407061015146320542974792824410660495018981811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f244d456699a1ac0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH3 = N3.frac (15964008789655406247411548141779766657769902685015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a057a8ed612b999c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10959061918901584139001 : Int) * (15964008789655406247411548141779766657769902685015 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-24992937257103247438350435553008531791200464531403142985401543839967145 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH3) = N3.frac (-24992937257103247438350435553008531791200464531403142985401543839967145) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-24992937257103247438350435553008531791200464531403142985401543839967145 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19310353026276711388224520330407061015146320542974792824410660495018981811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH3)) = N3.frac (19310353026276711388224520330407061015146320542974792824410660495018981811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19310353026276711388224520330407061015146320542974792824410660495018981811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19310353026276711388224520330407061015146320542974792824410660495018981811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH3)) = q11EdgeS004G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 2 3 q11EdgeS004G023082P04AtanH3 q11EdgeS004G023082P04AtanH2 q11EdgeS004G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_eeda7ee1bad68f8d : q11EdgeS004G023082P04AtanH1 = N3.frac (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanH1_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 1 5 = q11EdgeS004G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH1 = N3.frac (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eeda7ee1bad68f8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH2 = N3.frac (19310353026276711388224520330407061015146320542974792824410660495018981811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f244d456699a1ac0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10959061918901584139001 : Int) * (19310353026276711388224520330407061015146320542974792824410660495018981811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-211623354490815069111969297952510975421558732805527702902709617632032190569712186663222114710811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH2) = N3.frac (-211623354490815069111969297952510975421558732805527702902709617632032190569712186663222114710811) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-211623354490815069111969297952510975421558732805527702902709617632032190569712186663222114710811 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH2)) = N3.frac (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH2)) = q11EdgeS004G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 1 4 q11EdgeS004G023082P04AtanH2 q11EdgeS004G023082P04AtanH1 q11EdgeS004G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74406c5b12d7e3b6 : q11EdgeS004G023082P04AtanH0 = N3.frac (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanH0_exact : hsum (-q11EdgeS004G023082P04AtanDown ^ 2) 0 6 = q11EdgeS004G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge8 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (-10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P04AtanH0 = N3.frac (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74406c5b12d7e3b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P04AtanH1 = N3.frac (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eeda7ee1bad68f8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-10959061918901584139001 : Int) * (116844416912177609324390285945467833376884072531199319238379159577325988346226093691273248437379247 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-426835066606168620606015608069609374239337462856885094400692528238056541606381205558322106150187354373684894357133570749 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH1) = N3.frac (-426835066606168620606015608069609374239337462856885094400692528238056541606381205558322106150187354373684894357133570749) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-426835066606168620606015608069609374239337462856885094400692528238056541606381205558322106150187354373684894357133570749 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH1)) = N3.frac (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P04AtanDown ^ 2)) * q11EdgeS004G023082P04AtanH1)) = q11EdgeS004G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P04AtanDown ^ 2) 0 5 q11EdgeS004G023082P04AtanH1 q11EdgeS004G023082P04AtanH0 q11EdgeS004G023082P04AtanH1_exact hBridge33
theorem q11EdgeS004G023082P04AtanP0_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c283224421d67642 : q11EdgeS004G023082P04AtanP1 = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP1_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP1 = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c283224421d67642
  have hBridge2 : q11EdgeS004G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP0 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10959061918901584139001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10959061918901584139001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP0 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 0 q11EdgeS004G023082P04AtanP0 q11EdgeS004G023082P04AtanP1 q11EdgeS004G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_851bec7d6276df54 : q11EdgeS004G023082P04AtanP2 = N3.frac (120101038142318871532010209287534174489278001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP2_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP2 = N3.frac (120101038142318871532010209287534174489278001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_851bec7d6276df54
  have hBridge2 : q11EdgeS004G023082P04AtanP1 = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c283224421d67642
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10959061918901584139001 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (120101038142318871532010209287534174489278001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP1 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (120101038142318871532010209287534174489278001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120101038142318871532010209287534174489278001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (120101038142318871532010209287534174489278001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP1 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 1 q11EdgeS004G023082P04AtanP1 q11EdgeS004G023082P04AtanP2 q11EdgeS004G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71dee865702c4f24 : q11EdgeS004G023082P04AtanP3 = N3.frac (1316194713526033400285856222882007038120256952423544923437715417001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP3_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP3 = N3.frac (1316194713526033400285856222882007038120256952423544923437715417001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71dee865702c4f24
  have hBridge2 : q11EdgeS004G023082P04AtanP2 = N3.frac (120101038142318871532010209287534174489278001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_851bec7d6276df54
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120101038142318871532010209287534174489278001 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1316194713526033400285856222882007038120256952423544923437715417001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP2 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (1316194713526033400285856222882007038120256952423544923437715417001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1316194713526033400285856222882007038120256952423544923437715417001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1316194713526033400285856222882007038120256952423544923437715417001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP2 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 2 q11EdgeS004G023082P04AtanP2 q11EdgeS004G023082P04AtanP3 q11EdgeS004G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f77803e2ec92e9c : q11EdgeS004G023082P04AtanP4 = N3.frac (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP4_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP4 = N3.frac (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f77803e2ec92e9c
  have hBridge2 : q11EdgeS004G023082P04AtanP3 = N3.frac (1316194713526033400285856222882007038120256952423544923437715417001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71dee865702c4f24
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1316194713526033400285856222882007038120256952423544923437715417001 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP3 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP3 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 3 q11EdgeS004G023082P04AtanP3 q11EdgeS004G023082P04AtanP4 q11EdgeS004G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c09cf4888d50e41 : q11EdgeS004G023082P04AtanP5 = N3.frac (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP5_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP5 = N3.frac (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c09cf4888d50e41
  have hBridge2 : q11EdgeS004G023082P04AtanP4 = N3.frac (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f77803e2ec92e9c
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14424259362862732416220813918205015608856834541958083026956158641454985987205310262556001 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP4 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP4 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 4 q11EdgeS004G023082P04AtanP4 q11EdgeS004G023082P04AtanP5 q11EdgeS004G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3296eee063b036c8 : q11EdgeS004G023082P04AtanP6 = N3.frac (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanP6_exact : (q11EdgeS004G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P04AtanP6 = N3.frac (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3296eee063b036c8
  have hBridge2 : q11EdgeS004G023082P04AtanP5 = N3.frac (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c09cf4888d50e41
  have hBridge3 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104685538251 : Int) * (104685538251 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10959061918901584139001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P04AtanDown ^ 2) = (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanDown) := pow_two q11EdgeS004G023082P04AtanDown
  have hBridge10 : (q11EdgeS004G023082P04AtanDown ^ 2) = N3.frac (10959061918901584139001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158076351491908597742423356729993648358358825179910755813383000117626693206135910352925071556751539411130695001 : Int) * (10959061918901584139001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P04AtanP5 * (q11EdgeS004G023082P04AtanDown ^ 2)) = N3.frac (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P04AtanP5 * (q11EdgeS004G023082P04AtanDown ^ 2)) = q11EdgeS004G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P04AtanDown ^ 2) 5 q11EdgeS004G023082P04AtanP5 q11EdgeS004G023082P04AtanP6 q11EdgeS004G023082P04AtanP5_exact hBridge19
def q11EdgeS004G023082P04AtanSeries : QI := ⟨((232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323 : Rat) / (715 * 2 ^ 520)), ((232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G023082P04AtanShifted : QI := ⟨((130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051 : Rat) / (68187713623046875 * 2 ^ 520)), ((26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G023082P04AtanPositive : QI := ⟨((47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Rat) / (13637542724609375 * 2 ^ 520)), ((236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G023082P04AtanValue : QI := ⟨((1112951970277 : Rat) / 1099511627776), ((1112951970279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ca969ae7c27b998a : q11EdgeS004G023082P04AtanSeries.lo = N3.frac (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db28278747decc2d : q11EdgeS004G023082P04AtanSeries.hi = N3.frac (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanSeries_exact : atser q11EdgeS004G023082P04AtanRatio = q11EdgeS004G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P04AtanRatio q11EdgeS004G023082P04AtanDown q11EdgeS004G023082P04AtanUp q11EdgeS004G023082P04AtanH0 q11EdgeS004G023082P04AtanP6 q11EdgeS004G023082P04AtanSeries
    q11EdgeS004G023082P04AtanDown_exact q11EdgeS004G023082P04AtanUp_exact q11EdgeS004G023082P04AtanH0_exact q11EdgeS004G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04AtanDown = N3.frac (104685538251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P04AtanUp = N3.frac (26171384563) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G023082P04AtanH0 = N3.frac (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74406c5b12d7e3b6
  have hBridge7 : q11EdgeS004G023082P04AtanP6 = N3.frac (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3296eee063b036c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104685538251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104685538251 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (104685538251 : Int) * (141596908228173803810469538852096043713894481142750408111285572081497562669319884499072172324257393374600989564143978564931 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (14823148552543825374677078463771431015736668805847196039679846420922030786182356432882521869860710929286345864879646286130408287675681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) = N3.frac (14823148552543825374677078463771431015736668805847196039679846420922030786182356432882521869860710929286345864879646286130408287675681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104685538251 : Int) * (1732368523913877129912024436687194414554617020295749161174282469039700281649734122998791912550750044029758696274797658126359319834001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) = N3.frac (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat)) = N3.frac (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((14823148552543825374677078463771431015736668805847196039679846420922030786182356432882521869860710929286345864879646286130408287675681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) - ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat))) = N3.frac (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((14823148552543825374677078463771431015736668805847196039679846420922030786182356432882521869860710929286345864879646286130408287675681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (181353931375014592513119330431664018606730911206826292144811511490134267072218714917169969588120990713017238181175221447072209567852654655872251 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232961131171004800882555485687065651315909440144772854836759790200155748704921857372843737381639145937090790764689137750593716365493567115113549042383097149933 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) + ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat))) = N3.frac (232961131171004800882555485687065651315909440144772854836759790200155748704921857372843737381639145937090790764689137750593716365493567115113549042383097149933) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26171384563 : Int) * 1099511627776 - (104685538251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G023082P04AtanUp - q11EdgeS004G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((232961131171004800882555485687065651315909440144772854836759790200155748704921857372843737381639145937090790764689137750593716365493567115113549042383097149933 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) + ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P04AtanUp - q11EdgeS004G023082P04AtanDown)) = N3.frac (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P04AtanSeries.lo = N3.frac (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca969ae7c27b998a
  have hBridge52 : q11EdgeS004G023082P04AtanSeries.hi = N3.frac (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db28278747decc2d
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) - ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat))) = q11EdgeS004G023082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanH0) + ((q11EdgeS004G023082P04AtanDown * q11EdgeS004G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P04AtanUp - q11EdgeS004G023082P04AtanDown)) = q11EdgeS004G023082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_acaacf257fb63956 : q11EdgeS004G023082P04AtanShifted.lo = N3.frac (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8811f855e3270e77 : q11EdgeS004G023082P04AtanShifted.hi = N3.frac (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanShifted_exact : atanS q11EdgeS004G023082P04AtanReduced = q11EdgeS004G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P04AtanReduced q11EdgeS004G023082P04AtanRatio q11EdgeS004G023082P04AtanIndex q11EdgeS004G023082P04AtanSeries q11EdgeS004G023082P04AtanShifted
    q11EdgeS004G023082P04AtanIndex_exact q11EdgeS004G023082P04AtanRatio_exact q11EdgeS004G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P04AtanSeries.lo = N3.frac (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca969ae7c27b998a
  have hBridge9 : q11EdgeS004G023082P04AtanSeries.hi = N3.frac (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db28278747decc2d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (232961131170984851950104234081889208189561957102726114436527039308019819438657942603465793322998257240436097455710705854393787091134389172061085250370951202323 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082P04AtanSeries.lo) = N3.frac (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (232961131173236851096031420132503493335211554053383102508765244573020045931053998166099869800025164800781187524068414006345522100863812417724240166377094625773 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082P04AtanSeries.hi) = N3.frac (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P04AtanShifted.lo = N3.frac (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acaacf257fb63956
  have hBridge21 : q11EdgeS004G023082P04AtanShifted.hi = N3.frac (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8811f855e3270e77
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082P04AtanSeries.lo) = q11EdgeS004G023082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082P04AtanSeries.hi) = q11EdgeS004G023082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_042a87ce028c6b2a : q11EdgeS004G023082P04AtanPositive.lo = N3.frac (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf77ccff48cdedf7 : q11EdgeS004G023082P04AtanPositive.hi = N3.frac (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P04AtanPositive_exact : atanP q11EdgeS004G023082P04AtanMagnitude = q11EdgeS004G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P04AtanMagnitude q11EdgeS004G023082P04AtanReduced q11EdgeS004G023082P04AtanShifted q11EdgeS004G023082P04AtanPositive
    q11EdgeS004G023082P04AtanReduced_exact q11EdgeS004G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04AtanMagnitude = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (1 : Int) * 293852636837500000000 < (470192369907880160251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176339733070380160250 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P04AtanShifted.lo = N3.frac (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acaacf257fb63956
  have hBridge24 : q11EdgeS004G023082P04AtanShifted.hi = N3.frac (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8811f855e3270e77
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) - (26146487070494670292212030947389936054640401822309591975121038735518563540021839297646305090025160082930037670317563751082635056613171084328922108376823623093321681991010937 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P04AtanShifted.hi) = N3.frac (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (130732435352258584086222150508919382219579226739423422775060070731349392504772418205179757322198824248976083170857554267635835496435999535908962765593602013284888132634758051 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P04AtanShifted.lo) = N3.frac (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P04AtanPositive.lo = N3.frac (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_042a87ce028c6b2a
  have hBridge46 : q11EdgeS004G023082P04AtanPositive.hi = N3.frac (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf77ccff48cdedf7
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P04AtanShifted.hi) = q11EdgeS004G023082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P04AtanShifted.lo) = q11EdgeS004G023082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P04AtanValue_exact : atanI q11EdgeS004G023082P04AtanArgument = q11EdgeS004G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P04AtanArgument q11EdgeS004G023082P04AtanMagnitude q11EdgeS004G023082P04AtanPositive q11EdgeS004G023082P04AtanValue
    q11EdgeS004G023082P04AtanMagnitude_exact q11EdgeS004G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04AtanArgument = N3.frac (470192369907880160251) (293852636837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293852636837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293852636837499999999 rfl
  have hInt7 : (0 : Int) * 293852636837500000000 ≤ (470192369907880160251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470192369907880160251 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P04AtanPositive.lo = N3.frac (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_042a87ce028c6b2a
  have hBridge10 : q11EdgeS004G023082P04AtanPositive.hi = N3.frac (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf77ccff48cdedf7
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1112951970277 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37991150213465536952469463922414556581764758526434288511394032249677680903756183025255669767441664185144968634226525864580478279344254750679136354392420749112399563275108352 rfl
  have hInt13 : (47381681115094208850559298029960535237199067428267952653094143253918316314532769123333396331244323572583222094754985754981584675005026043947597802666398421806630444142785927 : Int) * 1099511627776 < ((1112951970277 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8818335479449291788719148742220111294933222731981537978217034314097032384830663109575092552818765262112710948797583150851328489261906369983461590135656050887600436724891647 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P04AtanPositive.lo) = N3.frac (1112951970277) 1099511627776 := root129_rdn_cert (1112951970277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1112951970279 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192047549790755259364521720957943436576373052787697193505420366358762786360688279736075836529042253512117005743959189731371699684424377980934120341340162155634922051457777663 rfl
  have hInt17 : (236908405575685811628804731520155844958147834830080167062933288747295402430240900563813117616363265181960984712511703998866705151230588830859431958837662239231437446647428189 : Int) * 1099511627776 ≤ (1112951970279 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41999878673818884341421342365229902807116853504381938942634966460110780082245950938077975072259893724171392171161355345787334158606427622378869381300221844365077948542222336 rfl
  have hBridge18 : (rup q11EdgeS004G023082P04AtanPositive.hi) = N3.frac (1112951970279) 1099511627776 := root129_rup_cert (1112951970279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P04AtanValue.lo = N3.frac (1112951970277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082P04AtanValue.hi = N3.frac (1112951970279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1112951970277 : Int) * 1099511627776 = (1112951970277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P04AtanPositive.lo) = q11EdgeS004G023082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1112951970279 : Int) * 1099511627776 = (1112951970279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P04AtanPositive.hi) = q11EdgeS004G023082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P04 : EV := ⟨⟨((35520517267 : Rat) / 549755813888), ((71041034537 : Rat) / 1099511627776)⟩, ⟨((459134776037 : Rat) / 1099511627776), ((918269552075 : Rat) / 2199023255552)⟩, ⟨((1112951970277 : Rat) / 1099511627776), ((1112951970279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082P04AtU_exact : edge q11EdgeS004G023082P04U q11EdgeS004G023082Y = q11EdgeS004G023082P04 := by
  refine q11Edge082_exact q11EdgeS004G023082P04U q11EdgeS004G023082Y q11EdgeS004G023082P04LogArgument q11EdgeS004G023082P04AtanArgument q11EdgeS004G023082P04LogValue q11EdgeS004G023082P04AtanValue q11EdgeS004G023082P04
    q11EdgeS004G023082P04LogArgument_exact q11EdgeS004G023082P04AtanArgument_exact q11EdgeS004G023082P04LogValue_exact q11EdgeS004G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P04U = N3.frac (470192369907880160251) (365191213166096245000) := rfl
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
  have hInt18 : (0 : Int) * 365191213166096245000 ≤ (470192369907880160251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470192369907880160251 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P04LogValue.lo = N3.frac (459134776037) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P04LogValue.hi = N3.frac (918269552075) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (459134776037 : Int) * (1099511627776 : Int) = (459134776037 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) = N3.frac (459134776037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (918269552075 : Int) * (2199023255552 : Int) = (918269552075 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) = N3.frac (918269552075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P04AtanValue.lo = N3.frac (1112951970277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082P04AtanValue.hi = N3.frac (1112951970279) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((459134776037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-640376851739 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-640376851739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (470192369907880160251 : Int) * (-640376851739 : Int) * (401531985237746684995431301120000 : Int) = (-301100309553307618468834188026489 : Int) * 365191213166096245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (-301100309553307618468834188026489) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1112951970277 : Int) * (2509574907735916781221445632 : Int) = (2044024194621171095493671875 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.lo) = N3.frac (2044024194621171095493671875) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (401531985237746684995431301120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-301100309553307618468834188026489 : Int) * 2509574907735916781221445632 + (2044024194621171095493671875 : Int) * 401531985237746684995431301120000) * (401531985237746684995431301120000 : Int) = (25943561586079756810153311973511 : Int) * 401531985237746684995431301120000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.lo)) = N3.frac (25943561586079756810153311973511) (401531985237746684995431301120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((918269552075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1280753703477 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1280753703477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (470192369907880160251 : Int) * (-1280753703477 : Int) * (803063970475493369990862602240000 : Int) = (-602200619106145044567760495892727 : Int) * 365191213166096245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (-602200619106145044567760495892727) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1112951970279 : Int) * (2509574907735916781221445632 : Int) = (2044024194624844253454140625 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.hi) = N3.frac (2044024194624844253454140625) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (803063970475493369990862602240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-602200619106145044567760495892727 : Int) * 2509574907735916781221445632 + (2044024194624844253454140625 : Int) * 803063970475493369990862602240000) * (803063970475493369990862602240000 : Int) = (51887123173805116537564504107273 : Int) * 803063970475493369990862602240000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.hi)) = N3.frac (51887123173805116537564504107273) (803063970475493369990862602240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (401531985237746684995431301120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (71041034534 : Int) * 401531985237746684995431301120000 ≤ (25943561586079756810153311973511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37117303789434757022157725761536 rfl
  have hInt80 : (25943561586079756810153311973511 : Int) * 1099511627776 < ((71041034534 : Int)+1) * 401531985237746684995431301120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364414681448311927973273575358463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.lo))) = N3.frac (71041034534) 1099511627776 := root129_rdn_cert (71041034534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (803063970475493369990862602240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((71041034537 : Int)-1) * 803063970475493369990862602240000 < (51887123173805116537564504107273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277466208855028831423302989774847 rfl
  have hInt84 : (51887123173805116537564504107273 : Int) * 1099511627776 ≤ (71041034537 : Int) * 803063970475493369990862602240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525597761620464538567559612465152 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.hi))) = N3.frac (71041034537) 1099511627776 := root129_rup_cert (71041034537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P04.g.lo = N3.frac (35520517267) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (71041034534 : Int) * 549755813888 = (35520517267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.lo))) = q11EdgeS004G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P04.g.hi = N3.frac (71041034537) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (71041034537 : Int) * 1099511627776 = (71041034537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P04AtanValue.hi))) = q11EdgeS004G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P04.l.lo = N3.frac (459134776037) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (459134776037 : Int) * 1099511627776 = (459134776037 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.lo) = q11EdgeS004G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P04.l.hi = N3.frac (918269552075) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (918269552075 : Int) * 2199023255552 = (918269552075 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P04LogValue.hi) = q11EdgeS004G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P04.a.lo = N3.frac (1112951970277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1112951970277 : Int) * 1099511627776 = (1112951970277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082P04AtanValue.lo = q11EdgeS004G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P04.a.hi = N3.frac (1112951970279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1112951970279 : Int) * 1099511627776 = (1112951970279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082P04AtanValue.hi = q11EdgeS004G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P04_exact : edge (q11EdgeS004G023082X - pinnedEdge 4) q11EdgeS004G023082Y = q11EdgeS004G023082P04 := by
  rw [q11EdgeS004G023082P04U_exact]
  exact q11EdgeS004G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
