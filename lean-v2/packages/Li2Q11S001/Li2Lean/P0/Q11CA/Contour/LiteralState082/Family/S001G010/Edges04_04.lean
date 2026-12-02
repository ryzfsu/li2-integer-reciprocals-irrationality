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
def q11EdgeS001G010082P04U : Rat := ((517202539460685661699 : Rat) / 312969296311169005000)
def q11EdgeS001G010082P04LogArgument : Rat := ((268267540820020040010623236417045475566601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082P04AtanArgument : Rat := ((517202539460685661699 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082P04U_exact : q11EdgeS001G010082X - pinnedEdge 4 = q11EdgeS001G010082P04U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (24 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (517202539460685661699 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 4) = N3.frac (517202539460685661699) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P04U = N3.frac (517202539460685661699) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517202539460685661699 : Int) * 312969296311169005000 = (517202539460685661699 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 4) = q11EdgeS001G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P04LogArgument_exact : q11EdgeS001G010082P04U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P04LogArgument := by
  have hBridge1 : q11EdgeS001G010082P04U = N3.frac (517202539460685661699) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517202539460685661699 : Int) * (517202539460685661699 : Int) * (97949780433508304960567109672690025000000 : Int) = (267498466824582109035466986417045475566601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082P04U * q11EdgeS001G010082P04U) = N3.frac (267498466824582109035466986417045475566601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04U ^ 2) = (q11EdgeS001G010082P04U * q11EdgeS001G010082P04U) := pow_two q11EdgeS001G010082P04U
  have hBridge8 : (q11EdgeS001G010082P04U ^ 2) = N3.frac (267498466824582109035466986417045475566601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267498466824582109035466986417045475566601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P04U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P04LogArgument = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 = (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P04U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P04AtanArgument_exact : q11EdgeS001G010082P04U / q11EdgeS001G010082Y = q11EdgeS001G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P04U = N3.frac (517202539460685661699) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517202539460685661699 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (517202539460685661699 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P04U / q11EdgeS001G010082Y) = N3.frac (517202539460685661699) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P04AtanArgument = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517202539460685661699 : Int) * 27732183387500000000 = (517202539460685661699 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P04U / q11EdgeS001G010082Y) = q11EdgeS001G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P04LogK : Int := 2
def q11EdgeS001G010082P04LogDown : Rat := ((752843138547 : Rat) / 1099511627776)
def q11EdgeS001G010082P04LogUp : Rat := ((188210784637 : Rat) / 274877906944)
def q11EdgeS001G010082P04LogY : Rat := ((-346668489229 : Rat) / 1852354766323)
theorem q11EdgeS001G010082P04LogK_exact : logRed q11EdgeS001G010082P04LogArgument = q11EdgeS001G010082P04LogK := by
  have hBridge1 : q11EdgeS001G010082P04LogArgument = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-41556177964478707388123176780327061006599 : Int) * 268267540820020040010623236417045475566601 + (113815198146131367558268634549933897058117 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P04LogArgument.num = (268267540820020040010623236417045475566601 : Int) ∧ q11EdgeS001G010082P04LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-41556177964478707388123176780327061006599) (113815198146131367558268634549933897058117) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268267540820020040010623236417045475566601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268267540820020040010623236417045475566601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268267540820020040010623236417045475566601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268267540820020040010623236417045475566601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P04LogArgument / pow2z (1 : Int)) = N3.frac (268267540820020040010623236417045475566601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195899560867016609921134219345380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195899560867016609921134219345380049999999 rfl
  have hInt41 : (4 : Int) * 195899560867016609921134219345380050000000 < (268267540820020040010623236417045475566601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21204378991993680347332831869616226699802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268267540820020040010623236417045475566601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G010082P04LogDown_exact : rdn (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK) = q11EdgeS001G010082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogArgument = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268267540820020040010623236417045475566601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK) = N3.frac (268267540820020040010623236417045475566601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752843138547 : Int) * 391799121734033219842268438690760100000000 ≤ (268267540820020040010623236417045475566601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277069830207595329121671579809926709509376 rfl
  have hInt18 : (268267540820020040010623236417045475566601 : Int) * 1099511627776 < ((752843138547 : Int)+1) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114729291526437890720596858880833390490623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK)) = N3.frac (752843138547) 1099511627776 := root129_rdn_cert (752843138547 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P04LogDown = N3.frac (752843138547) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752843138547 : Int) * 1099511627776 = (752843138547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK)) = q11EdgeS001G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P04LogUp_exact : rup (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK) = q11EdgeS001G010082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogArgument = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391799121734033219842268438690760100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268267540820020040010623236417045475566601 : Int) * 1 * (391799121734033219842268438690760100000000 : Int) = (268267540820020040010623236417045475566601 : Int) * 97949780433508304960567109672690025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK) = N3.frac (268267540820020040010623236417045475566601) (391799121734033219842268438690760100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391799121734033219842268438690760100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752843138548 : Int)-1) * 391799121734033219842268438690760100000000 < (268267540820020040010623236417045475566601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277069830207595329121671579809926709509375 rfl
  have hInt18 : (268267540820020040010623236417045475566601 : Int) * 1099511627776 ≤ (752843138548 : Int) * 391799121734033219842268438690760100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114729291526437890720596858880833390490624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK)) = N3.frac (752843138548) 1099511627776 := root129_rup_cert (752843138548 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P04LogUp = N3.frac (188210784637) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752843138548 : Int) * 274877906944 = (188210784637 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P04LogArgument / pow2z q11EdgeS001G010082P04LogK)) = q11EdgeS001G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P04LogY_exact : logCoordinate q11EdgeS001G010082P04LogDown = q11EdgeS001G010082P04LogY := by
  have hBridge1 : q11EdgeS001G010082P04LogDown = N3.frac (752843138547) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752843138547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346668489229 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P04LogDown - (1 : Rat)) = N3.frac (-346668489229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752843138547 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852354766323 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P04LogDown + (1 : Rat)) = N3.frac (1852354766323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346668489229 : Int) * 1099511627776 * (1852354766323 : Int) = (-346668489229 : Int) * 1099511627776 * (1852354766323 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P04LogDown - (1 : Rat)) / (q11EdgeS001G010082P04LogDown + (1 : Rat))) = N3.frac (-346668489229) (1852354766323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P04LogDown = ((q11EdgeS001G010082P04LogDown - (1 : Rat)) / (q11EdgeS001G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P04LogDown = N3.frac (-346668489229) (1852354766323) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt23 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346668489229 : Int) * 1852354766323 = (-346668489229 : Int) * 1852354766323 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P04LogDown = q11EdgeS001G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P04LogH0 : Rat := ((1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852 : Rat) / 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785)
def q11EdgeS001G010082P04LogH1 : Rat := ((163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787 : Rat) / 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665)
def q11EdgeS001G010082P04LogH2 : Rat := ((28714857171605750500167023358945892776056259541936652311238627342164310496352 : Rat) / 139974279917173744054018083003184355251783598930846191671769826342233806416385)
def q11EdgeS001G010082P04LogH3 : Rat := ((1198214230431222395572122697458522368842030664786015 : Rat) / 8158867933262028040925705481960676706042011905371013)
def q11EdgeS001G010082P04LogH4 : Rat := ((38825011356333750885473588 : Rat) / 339690599851634057559092571)
def q11EdgeS001G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P04LogP1 : Rat := ((120179041424317289014441 : Rat) / 3431218180319535934940329)
def q11EdgeS001G010082P04LogP2 : Rat := ((14443001997667770926995870818726652941106542481 : Rat) / 11773258200955307418363211373680630167448790628241)
def q11EdgeS001G010082P04LogP3 : Rat := ((1735746135369212399494589040218679091555064932699777081823773588968121 : Rat) / 40396617580713923247912866667585672511337257988700199616672388554757231289)
def q11EdgeS001G010082P04LogP4 : Rat := ((208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361 : Rat) / 138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081)
def q11EdgeS001G010082P04LogP5 : Rat := ((25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201 : Rat) / 475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649)
def q11EdgeS001G010082P04LogP6 : Rat := ((3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641 : Rat) / 1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521)
theorem q11EdgeS001G010082P04LogH6_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 6 0 = q11EdgeS001G010082P04LogH6 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P04LogH5_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 5 1 = q11EdgeS001G010082P04LogH5 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3431218180319535934940329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH6)) = q11EdgeS001G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 5 0 q11EdgeS001G010082P04LogH6 q11EdgeS001G010082P04LogH5 q11EdgeS001G010082P04LogH6_exact hBridge32
theorem q11EdgeS001G010082P04LogH4_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 4 2 = q11EdgeS001G010082P04LogH4 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH4 = N3.frac (38825011356333750885473588) (339690599851634057559092571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37743399983514895284343619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (1 : Int) * (37743399983514895284343619 : Int) = (120179041424317289014441 : Int) * 3431218180319535934940329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH5) = N3.frac (120179041424317289014441) (37743399983514895284343619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37743399983514895284343619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339690599851634057559092571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37743399983514895284343619 + (120179041424317289014441 : Int) * 9) * (339690599851634057559092571 : Int) = (38825011356333750885473588 : Int) * 9 * 37743399983514895284343619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH5)) = N3.frac (38825011356333750885473588) (339690599851634057559092571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339690599851634057559092571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339690599851634057559092571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38825011356333750885473588 : Int) * 339690599851634057559092571 = (38825011356333750885473588 : Int) * 339690599851634057559092571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH5)) = q11EdgeS001G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 4 1 q11EdgeS001G010082P04LogH5 q11EdgeS001G010082P04LogH4 q11EdgeS001G010082P04LogH5_exact hBridge32
theorem q11EdgeS001G010082P04LogH3_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 3 3 = q11EdgeS001G010082P04LogH3 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH3 = N3.frac (1198214230431222395572122697458522368842030664786015) (8158867933262028040925705481960676706042011905371013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH4 = N3.frac (38825011356333750885473588) (339690599851634057559092571) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339690599851634057559092571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1165552561894575434417957925994382386577430272195859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (38825011356333750885473588 : Int) * (1165552561894575434417957925994382386577430272195859 : Int) = (4665952648092423022023538780591426037800056084308 : Int) * 3431218180319535934940329 * 339690599851634057559092571 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH4) = N3.frac (4665952648092423022023538780591426037800056084308) (1165552561894575434417957925994382386577430272195859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1165552561894575434417957925994382386577430272195859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8158867933262028040925705481960676706042011905371013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1165552561894575434417957925994382386577430272195859 + (4665952648092423022023538780591426037800056084308 : Int) * 7) * (8158867933262028040925705481960676706042011905371013 : Int) = (1198214230431222395572122697458522368842030664786015 : Int) * 7 * 1165552561894575434417957925994382386577430272195859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH4)) = N3.frac (1198214230431222395572122697458522368842030664786015) (8158867933262028040925705481960676706042011905371013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8158867933262028040925705481960676706042011905371013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8158867933262028040925705481960676706042011905371013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198214230431222395572122697458522368842030664786015 : Int) * 8158867933262028040925705481960676706042011905371013 = (1198214230431222395572122697458522368842030664786015 : Int) * 8158867933262028040925705481960676706042011905371013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH4)) = q11EdgeS001G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 3 2 q11EdgeS001G010082P04LogH4 q11EdgeS001G010082P04LogH3 q11EdgeS001G010082P04LogH4_exact hBridge32
theorem q11EdgeS001G010082P04LogH2_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 2 4 = q11EdgeS001G010082P04LogH2 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH2 = N3.frac (28714857171605750500167023358945892776056259541936652311238627342164310496352) (139974279917173744054018083003184355251783598930846191671769826342233806416385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH3 = N3.frac (1198214230431222395572122697458522368842030664786015) (8158867933262028040925705481960676706042011905371013) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8158867933262028040925705481960676706042011905371013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27994855983434748810803616600636871050356719786169238334353965268446761283277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (1198214230431222395572122697458522368842030664786015 : Int) * (27994855983434748810803616600636871050356719786169238334353965268446761283277 : Int) = (144000237634200337872681351661804345139907951153482795376932414743509842615 : Int) * 3431218180319535934940329 * 8158867933262028040925705481960676706042011905371013 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH3) = N3.frac (144000237634200337872681351661804345139907951153482795376932414743509842615) (27994855983434748810803616600636871050356719786169238334353965268446761283277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27994855983434748810803616600636871050356719786169238334353965268446761283277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139974279917173744054018083003184355251783598930846191671769826342233806416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27994855983434748810803616600636871050356719786169238334353965268446761283277 + (144000237634200337872681351661804345139907951153482795376932414743509842615 : Int) * 5) * (139974279917173744054018083003184355251783598930846191671769826342233806416385 : Int) = (28714857171605750500167023358945892776056259541936652311238627342164310496352 : Int) * 5 * 27994855983434748810803616600636871050356719786169238334353965268446761283277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH3)) = N3.frac (28714857171605750500167023358945892776056259541936652311238627342164310496352) (139974279917173744054018083003184355251783598930846191671769826342233806416385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139974279917173744054018083003184355251783598930846191671769826342233806416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139974279917173744054018083003184355251783598930846191671769826342233806416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28714857171605750500167023358945892776056259541936652311238627342164310496352 : Int) * 139974279917173744054018083003184355251783598930846191671769826342233806416385 = (28714857171605750500167023358945892776056259541936652311238627342164310496352 : Int) * 139974279917173744054018083003184355251783598930846191671769826342233806416385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH3)) = q11EdgeS001G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 2 3 q11EdgeS001G010082P04LogH3 q11EdgeS001G010082P04LogH2 q11EdgeS001G010082P04LogH3_exact hBridge32
theorem q11EdgeS001G010082P04LogH1_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 1 5 = q11EdgeS001G010082P04LogH1 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH1 = N3.frac (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787) (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH2 = N3.frac (28714857171605750500167023358945892776056259541936652311238627342164310496352) (139974279917173744054018083003184355251783598930846191671769826342233806416385) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139974279917173744054018083003184355251783598930846191671769826342233806416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (28714857171605750500167023358945892776056259541936652311238627342164310496352 : Int) * (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) = (3450924009519761874687974288559140206555776138544459955409062318623151481812849998246519837605819232 : Int) * 3431218180319535934940329 * 139974279917173744054018083003184355251783598930846191671769826342233806416385 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH2) = N3.frac (3450924009519761874687974288559140206555776138544459955409062318623151481812849998246519837605819232) (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 + (3450924009519761874687974288559140206555776138544459955409062318623151481812849998246519837605819232 : Int) * 3) * (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) = (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787 : Int) * 3 * 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH2)) = N3.frac (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787) (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787 : Int) * 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 = (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787 : Int) * 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH2)) = q11EdgeS001G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 1 4 q11EdgeS001G010082P04LogH2 q11EdgeS001G010082P04LogH1 q11EdgeS001G010082P04LogH2_exact hBridge32
theorem q11EdgeS001G010082P04LogH0_exact : hsum (q11EdgeS001G010082P04LogY ^ 2) 0 6 = q11EdgeS001G010082P04LogH0 := by
  have hBridge1 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt2 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge6 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge8 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P04LogH0 = N3.frac (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852) (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P04LogH1 = N3.frac (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787) (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665) := rfl
  have hInt19 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120179041424317289014441 : Int) * (163545022019167180947270366973922087476349499464949738184657388980670218097915514629413568781706782787 : Int) * (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) = (19654683975982375799896502190941035806095078251183552742953592470807858203489428347800499426717662610569183478868332093227067 : Int) * 3431218180319535934940329 * 480282294028942257217747178056088841809381169979215834687744979986141199848307993893501146832302890665 := rfl
  have hBridge23 : ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH1) = N3.frac (19654683975982375799896502190941035806095078251183552742953592470807858203489428347800499426717662610569183478868332093227067) (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 + (19654683975982375799896502190941035806095078251183552742953592470807858203489428347800499426717662610569183478868332093227067 : Int) * 1) * (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) = (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852 : Int) * 1 * 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH1)) = N3.frac (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852) (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852 : Int) * 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 = (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852 : Int) * 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P04LogY ^ 2) * q11EdgeS001G010082P04LogH1)) = q11EdgeS001G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 0 5 q11EdgeS001G010082P04LogH1 q11EdgeS001G010082P04LogH0 q11EdgeS001G010082P04LogH1_exact hBridge32
theorem q11EdgeS001G010082P04LogP0_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P04LogP0 := by
  have hBridge1 : q11EdgeS001G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P04LogP1_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P04LogP1 := by
  have hBridge1 : q11EdgeS001G010082P04LogP1 = N3.frac (120179041424317289014441) (3431218180319535934940329) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120179041424317289014441 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP0 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120179041424317289014441 : Int) * 3431218180319535934940329 = (120179041424317289014441 : Int) * 3431218180319535934940329 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP0 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 0 q11EdgeS001G010082P04LogP0 q11EdgeS001G010082P04LogP1 q11EdgeS001G010082P04LogP0_exact hBridge19
theorem q11EdgeS001G010082P04LogP2_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P04LogP2 := by
  have hBridge1 : q11EdgeS001G010082P04LogP2 = N3.frac (14443001997667770926995870818726652941106542481) (11773258200955307418363211373680630167448790628241) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP1 = N3.frac (120179041424317289014441) (3431218180319535934940329) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11773258200955307418363211373680630167448790628241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120179041424317289014441 : Int) * (120179041424317289014441 : Int) * (11773258200955307418363211373680630167448790628241 : Int) = (14443001997667770926995870818726652941106542481 : Int) * 3431218180319535934940329 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP1 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (14443001997667770926995870818726652941106542481) (11773258200955307418363211373680630167448790628241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11773258200955307418363211373680630167448790628241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11773258200955307418363211373680630167448790628241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14443001997667770926995870818726652941106542481 : Int) * 11773258200955307418363211373680630167448790628241 = (14443001997667770926995870818726652941106542481 : Int) * 11773258200955307418363211373680630167448790628241 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP1 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 1 q11EdgeS001G010082P04LogP1 q11EdgeS001G010082P04LogP2 q11EdgeS001G010082P04LogP1_exact hBridge19
theorem q11EdgeS001G010082P04LogP3_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P04LogP3 := by
  have hBridge1 : q11EdgeS001G010082P04LogP3 = N3.frac (1735746135369212399494589040218679091555064932699777081823773588968121) (40396617580713923247912866667585672511337257988700199616672388554757231289) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP2 = N3.frac (14443001997667770926995870818726652941106542481) (11773258200955307418363211373680630167448790628241) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (11773258200955307418363211373680630167448790628241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40396617580713923247912866667585672511337257988700199616672388554757231289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14443001997667770926995870818726652941106542481 : Int) * (120179041424317289014441 : Int) * (40396617580713923247912866667585672511337257988700199616672388554757231289 : Int) = (1735746135369212399494589040218679091555064932699777081823773588968121 : Int) * 11773258200955307418363211373680630167448790628241 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP2 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (1735746135369212399494589040218679091555064932699777081823773588968121) (40396617580713923247912866667585672511337257988700199616672388554757231289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40396617580713923247912866667585672511337257988700199616672388554757231289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40396617580713923247912866667585672511337257988700199616672388554757231289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1735746135369212399494589040218679091555064932699777081823773588968121 : Int) * 40396617580713923247912866667585672511337257988700199616672388554757231289 = (1735746135369212399494589040218679091555064932699777081823773588968121 : Int) * 40396617580713923247912866667585672511337257988700199616672388554757231289 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP2 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 2 q11EdgeS001G010082P04LogP2 q11EdgeS001G010082P04LogP3 q11EdgeS001G010082P04LogP2_exact hBridge19
theorem q11EdgeS001G010082P04LogP4_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P04LogP4 := by
  have hBridge1 : q11EdgeS001G010082P04LogP4 = N3.frac (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361) (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP3 = N3.frac (1735746135369212399494589040218679091555064932699777081823773588968121) (40396617580713923247912866667585672511337257988700199616672388554757231289) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (40396617580713923247912866667585672511337257988700199616672388554757231289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1735746135369212399494589040218679091555064932699777081823773588968121 : Int) * (120179041424317289014441 : Int) * (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 : Int) = (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361 : Int) * 40396617580713923247912866667585672511337257988700199616672388554757231289 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP3 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361) (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361 : Int) * 138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 = (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361 : Int) * 138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP3 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 3 q11EdgeS001G010082P04LogP3 q11EdgeS001G010082P04LogP4 q11EdgeS001G010082P04LogP3_exact hBridge19
theorem q11EdgeS001G010082P04LogP5_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P04LogP5 := by
  have hBridge1 : q11EdgeS001G010082P04LogP5 = N3.frac (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201) (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP4 = N3.frac (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361) (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208600306704635221673725724902187071485642141924014641830643195880229227211331524542257635361 : Int) * (120179041424317289014441 : Int) * (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 : Int) = (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201 : Int) * 138609608666361401794443630030617270363457769113770803661686862910863261139482826520490951466754081 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP4 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201) (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201 : Int) * 475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 = (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201 : Int) * 475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP4 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 4 q11EdgeS001G010082P04LogP4 q11EdgeS001G010082P04LogP5 q11EdgeS001G010082P04LogP4_exact hBridge19
theorem q11EdgeS001G010082P04LogP6_exact : (q11EdgeS001G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P04LogP6 := by
  have hBridge1 : q11EdgeS001G010082P04LogP6 = N3.frac (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641) (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521) := rfl
  have hBridge2 : q11EdgeS001G010082P04LogP5 = N3.frac (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201) (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649) := rfl
  have hBridge3 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hInt4 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge8 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge10 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge9.trans hBridge8
  have hInt11 : (475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25069384900581647824062510539405640409988999422563334109840478683470312831300079733140099436779233122844798841248201 : Int) * (120179041424317289014441 : Int) * (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 : Int) = (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641 : Int) * 475599809222995547184298525957815706613222627310591174824115520069872458908023987163494383931438061411057251122428052232649 * 3431218180319535934940329 := rfl
  have hBridge15 : (q11EdgeS001G010082P04LogP5 * (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641) (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641 : Int) * 1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 = (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641 : Int) * 1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 := rfl
  have hBridge19 : (q11EdgeS001G010082P04LogP5 * (q11EdgeS001G010082P04LogY ^ 2)) = q11EdgeS001G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04LogY ^ 2) 5 q11EdgeS001G010082P04LogP5 q11EdgeS001G010082P04LogP6 q11EdgeS001G010082P04LogP5_exact hBridge19
def q11EdgeS001G010082P04LogPositive : QI := ⟨((553895401369 : Rat) / 549755813888), ((276947701079 : Rat) / 274877906944)⟩
theorem q11EdgeS001G010082P04LogPositive_exact : logPos q11EdgeS001G010082P04LogArgument q11EdgeS001G010082P04LogK = q11EdgeS001G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P04LogArgument q11EdgeS001G010082P04LogK q11EdgeS001G010082P04LogDown q11EdgeS001G010082P04LogUp q11EdgeS001G010082P04LogY q11EdgeS001G010082P04LogH0 q11EdgeS001G010082P04LogP6 q11EdgeS001G010082P04LogPositive
    q11EdgeS001G010082P04LogDown_exact q11EdgeS001G010082P04LogUp_exact q11EdgeS001G010082P04LogY_exact q11EdgeS001G010082P04LogH0_exact q11EdgeS001G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04LogDown = N3.frac (752843138547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P04LogUp = N3.frac (188210784637) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G010082P04LogY = N3.frac (-346668489229) (1852354766323) := rfl
  have hBridge7 : q11EdgeS001G010082P04LogH0 = N3.frac (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852) (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785) := rfl
  have hBridge8 : q11EdgeS001G010082P04LogP6 = N3.frac (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641) (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752843138547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752843138546 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852354766323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852354766322 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346668489229 : Int) * 1 < (0 : Int) * 1852354766323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346668489228 rfl
  have hBridge16 : q11EdgeS001G010082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P04LogY) = N3.frac (346668489229) (1852354766323) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346668489229) (1852354766323))
  have hInt18 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346668489229 : Int) * (1667608022933661946793490894634772459220911481882381973508513869512915928319792543869308539749150545399882558618081533079355852 : Int) * (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) = (-578107153936572171583506469294004190168290393788504963828100003713035406973112537561871897495706114209858662270157359074964481381320118108 : Int) * 1852354766323 * 1647953338957679570993594392443831423414816403631198420765560277042108070116303115521508040322432882789313375139213200986128785 := rfl
  have hBridge22 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0) = N3.frac (-578107153936572171583506469294004190168290393788504963828100003713035406973112537561871897495706114209858662270157359074964481381320118108) (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-578107153936572171583506469294004190168290393788504963828100003713035406973112537561871897495706114209858662270157359074964481381320118108 : Int) * (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) = (-1156214307873144343167012938588008380336580787577009927656200007426070813946225075123743794991412228419717324540314718149928962762640236216 : Int) * 1 * 3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) = N3.frac (-1156214307873144343167012938588008380336580787577009927656200007426070813946225075123743794991412228419717324540314718149928962762640236216) (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3022833129002804033979514457351871386001004116337813976336894329652893407701595162653196339586461065516875125149139212287492835412767386226684051017095313377283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346668489229 : Int) * (3012814646449156215969935555886415589305140495928152863048507892110381993348256970779472034403423267049790382730157956751020764513554270641 : Int) * (3022833129002804033979514457351871386001004116337813976336894329652893407701595162653196339586461065516875125149139212287492835412767386226684051017095313377283 : Int) = (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 1852354766323 * 1631886711962445225255324902267885245135853842243377900155592153939823178547123016921303726718664626356324256536097296076130488267481931437040601521 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) = N3.frac (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789) (3022833129002804033979514457351871386001004116337813976336894329652893407701595162653196339586461065516875125149139212287492835412767386226684051017095313377283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852354766323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346668489229 : Int) * (-346668489229 : Int) * (3431218180319535934940329 : Int) = (120179041424317289014441 : Int) * 1852354766323 * 1852354766323 := rfl
  have hBridge37 : (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) = N3.frac (120179041424317289014441) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P04LogY ^ 2) = (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogY) := pow_two q11EdgeS001G010082P04LogY
  have hBridge39 : (q11EdgeS001G010082P04LogY ^ 2) = N3.frac (120179041424317289014441) (3431218180319535934940329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3431218180319535934940329 - (120179041424317289014441 : Int) * 1) * (3431218180319535934940329 : Int) = (3311039138895218645925888 : Int) * 1 * 3431218180319535934940329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2)) = N3.frac (3311039138895218645925888) (3431218180319535934940329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3022833129002804033979514457351871386001004116337813976336894329652893407701595162653196339586461065516875125149139212287492835412767386226684051017095313377283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3431218180319535934940329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2916957848347991323478839164352928374097295492454869822758350019435099701162455350368441984496715118839855254684365387653648643595567795048308523894575806283776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3311039138895218645925888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 3431218180319535934940329 * (2916957848347991323478839164352928374097295492454869822758350019435099701162455350368441984496715118839855254684365387653648643595567795048308523894575806283776 : Int) = (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 3022833129002804033979514457351871386001004116337813976336894329652893407701595162653196339586461065516875125149139212287492835412767386226684051017095313377283 * (3311039138895218645925888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))) = N3.frac (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789) (2916957848347991323478839164352928374097295492454869822758350019435099701162455350368441984496715118839855254684365387653648643595567795048308523894575806283776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2916957848347991323478839164352928374097295492454869822758350019435099701162455350368441984496715118839855254684365387653648643595567795048308523894575806283776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * (1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 : Int) = (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 1 * 2916957848347991323478839164352928374097295492454869822758350019435099701162455350368441984496715118839855254684365387653648643595567795048308523894575806283776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2)))) = N3.frac (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789) (1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G010082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G010082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188210784637 : Int) * 1099511627776 - (752843138547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752843138547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752843138547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752843138547 : Int) = (1 : Int) * 1099511627776 * (752843138547 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) / q11EdgeS001G010082P04LogDown) = N3.frac (1) (752843138547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1156214307873144343167012938588008380336580787577009927656200007426070813946225075123743794991412228419717324540314718149928962762640236216 : Int) * 1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 - (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555) * (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) = (-638045138926108504332923127419476763352539417417268780596923436561585576852208855415579010325538280511124898864372944749860633630566031475799861076153825695046263 : Int) * 3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 * 1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) = N3.frac (-638045138926108504332923127419476763352539417417268780596923436561585576852208855415579010325538280511124898864372944749860633630566031475799861076153825695046263) (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-638045138926108504332923127419476763352539417417268780596923436561585576852208855415579010325538280511124898864372944749860633630566031475799861076153825695046263 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) * (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Int) = (161860231520621441375769585571002169077677274090917215801503350458856131384364466944656276207245242661840445865635796776123993678198322007507842595518078300223947637752432063801 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogK : Rat) * L2.lo)) = N3.frac (161860231520621441375769585571002169077677274090917215801503350458856131384364466944656276207245242661840445865635796776123993678198322007507842595518078300223947637752432063801) (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1156214307873144343167012938588008380336580787577009927656200007426070813946225075123743794991412228419717324540314718149928962762640236216 : Int) * 1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 + (1044447901811532754752112002043633990268446785607000579161597170300589454140125771320587568692889856293978247902197551243409889737522434096216459425789 : Int) * 3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555) * (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) = (-638045136513433851148282463942098038631744899897156705844752098698296113457847216351888478574980996830549330825283192095784290258289186182123038313893804421473673 : Int) * 3052594222096160154114150429745136513222356710044215799369636037746505235851597156984479900312025824174049825447615706506737418703058907555 * 1458478924173995661739419582176464187048647746227434911379175009717549850581227675184220992248357559419927627342182693826824321797783897524154261947287903141888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) = N3.frac (-638045136513433851148282463942098038631744899897156705844752098698296113457847216351888478574980996830549330825283192095784290258289186182123038313893804421473673) (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752843138547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-638045136513433851148282463942098038631744899897156705844752098698296113457847216351888478574980996830549330825283192095784290258289186182123038313893804421473673 : Int) * 752843138547 + (1 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) * (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) = (-638045136511196275920231422930198544923528629912841741595888344189963896421466329051404147652550717295375444342452687099573599182769634759490232469736328185308553 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 * 752843138547 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) / q11EdgeS001G010082P04LogDown)) = N3.frac (-638045136511196275920231422930198544923528629912841741595888344189963896421466329051404147652550717295375444342452687099573599182769634759490232469736328185308553) (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-638045136511196275920231422930198544923528629912841741595888344189963896421466329051404147652550717295375444342452687099573599182769634759490232469736328185308553 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640) * (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Int) = (161860231750925418237347648658858475955541048079569890597905086591039879160017201761839046252318770870136745324522321321082782289320151873826506458678247740781285050119130811079 : Int) * 1684543157420964989309029617413816136041188146892687322642947136223770077421317964837775246046852981130016409580221011369982091676440401640398172549117528128880640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) / q11EdgeS001G010082P04LogDown)) + ((q11EdgeS001G010082P04LogK : Rat) * L2.hi)) = N3.frac (161860231750925418237347648658858475955541048079569890597905086591039879160017201761839046252318770870136745324522321321082782289320151873826506458678247740781285050119130811079) (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107790802738 : Int) * 160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 ≤ (161860231520621441375769585571002169077677274090917215801503350458856131384364466944656276207245242661840445865635796776123993678198322007507842595518078300223947637752432063801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142937191796066580731136464246132085795971983043125694658638371255412419790000342069958619930887778820902942771285083201860346094920785652957769888111387689766568572692595736576 rfl
  have hInt115 : (161860231520621441375769585571002169077677274090917215801503350458856131384364466944656276207245242661840445865635796776123993678198322007507842595518078300223947637752432063801 : Int) * 1099511627776 < ((1107790802738 : Int)+1) * 160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17713362614959896063013851745633521660348602865066684591215443463193582771694562718800158264193262622923390234641145452045721913162596156314821945872751574233431427307404263423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogK : Rat) * L2.lo))) = N3.frac (1107790802738) 1099511627776 := root129_rdn_cert (1107790802738 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107790804316 : Int)-1) * 160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 < (161860231750925418237347648658858475955541048079569890597905086591039879160017201761839046252318770870136745324522321321082782289320151873826506458678247740781285050119130811079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18913367967248654178197018899551687024478624311785899968959378353904099743832756956853296199402427664246383324637856643644511111194253342706868690293099293539260807746424930303 rfl
  have hInt119 : (161860231750925418237347648658858475955541048079569890597905086591039879160017201761839046252318770870136745324522321321082782289320151873826506458678247740781285050119130811079 : Int) * 1099511627776 ≤ (1107790804316 : Int) * 160650554411026476794150315991765607456320585908192379249853814718606002561694904788758778195081041443826333005926228653906068008083381809272591833984139264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141737186443777822615953297092213920431841961596406479280894436364701902817862147831905481995678613779579949681288372010261556896889128466565723143691039970460739192253575069696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) / q11EdgeS001G010082P04LogDown)) + ((q11EdgeS001G010082P04LogK : Rat) * L2.hi))) = N3.frac (1107790804316) 1099511627776 := root129_rup_cert (1107790804316 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P04LogPositive.lo = N3.frac (553895401369) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G010082P04LogPositive.hi = N3.frac (276947701079) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107790802738 : Int) * 549755813888 = (553895401369 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogK : Rat) * L2.lo))) = q11EdgeS001G010082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107790804316 : Int) * 274877906944 = (276947701079 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P04LogY * q11EdgeS001G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P04LogY) * q11EdgeS001G010082P04LogP6) / ((1 : Rat) - (q11EdgeS001G010082P04LogY ^ 2))))) + ((q11EdgeS001G010082P04LogUp - q11EdgeS001G010082P04LogDown) / q11EdgeS001G010082P04LogDown)) + ((q11EdgeS001G010082P04LogK : Rat) * L2.hi))) = q11EdgeS001G010082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P04LogValue : QI := ⟨((553895401369 : Rat) / 549755813888), ((276947701079 : Rat) / 274877906944)⟩
theorem q11EdgeS001G010082P04LogValue_exact : logI q11EdgeS001G010082P04LogArgument = q11EdgeS001G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P04LogArgument q11EdgeS001G010082P04LogK q11EdgeS001G010082P04LogPositive q11EdgeS001G010082P04LogValue q11EdgeS001G010082P04LogK_exact q11EdgeS001G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04LogArgument = N3.frac (268267540820020040010623236417045475566601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (268267540820020040010623236417045475566601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268267540820020040010623236417045475566600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P04LogPositive.lo = N3.frac (553895401369) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G010082P04LogPositive.hi = N3.frac (276947701079) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G010082P04LogValue.lo = N3.frac (553895401369) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G010082P04LogValue.hi = N3.frac (276947701079) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553895401369 : Int) * 549755813888 = (553895401369 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G010082P04LogPositive.lo = q11EdgeS001G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (276947701079 : Int) * 274877906944 = (276947701079 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G010082P04LogPositive.hi = q11EdgeS001G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P04AtanMagnitude : Rat := ((517202539460685661699 : Rat) / 27732183387500000000)
def q11EdgeS001G010082P04AtanReduced : Rat := ((27732183387500000000 : Rat) / 517202539460685661699)
def q11EdgeS001G010082P04AtanRatio : Rat := ((27732183387500000000 : Rat) / 517202539460685661699)
def q11EdgeS001G010082P04AtanDown : Rat := ((14738838159 : Rat) / 274877906944)
def q11EdgeS001G010082P04AtanUp : Rat := ((58955352637 : Rat) / 1099511627776)
def q11EdgeS001G010082P04AtanIndex : Nat := 0
theorem q11EdgeS001G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P04AtanArgument = q11EdgeS001G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P04AtanArgument = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (517202539460685661699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517202539460685661699 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P04AtanMagnitude = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517202539460685661699 : Int) * 27732183387500000000 = (517202539460685661699 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082P04AtanArgument = q11EdgeS001G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P04AtanMagnitude = q11EdgeS001G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P04AtanMagnitude = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (517202539460685661699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489470356073185661698 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (517202539460685661699 : Int) = (27732183387500000000 : Int) * 1 * (517202539460685661699 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P04AtanMagnitude) = N3.frac (27732183387500000000) (517202539460685661699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P04AtanReduced = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hInt14 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 517202539460685661699 = (27732183387500000000 : Int) * 517202539460685661699 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P04AtanMagnitude) = q11EdgeS001G010082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P04AtanIndex_exact : atIdx q11EdgeS001G010082P04AtanReduced = q11EdgeS001G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P04AtanReduced = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517202539460685661699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517202539460685661698 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 517202539460685661699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295345072360685661698 rfl
  have hBridge13 : q11EdgeS001G010082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P04AtanIndex]
theorem q11EdgeS001G010082P04AtanRatio_exact : (q11EdgeS001G010082P04AtanReduced - (q11EdgeS001G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P04AtanReduced * ((q11EdgeS001G010082P04AtanIndex : Rat) / 4)) = q11EdgeS001G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P04AtanReduced = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 517202539460685661699) * (517202539460685661699 : Int) = (27732183387500000000 : Int) * 517202539460685661699 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P04AtanReduced - ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (517202539460685661699) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517202539460685661699 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P04AtanReduced * ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P04AtanReduced * ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (517202539460685661699 : Int) = (27732183387500000000 : Int) * 517202539460685661699 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P04AtanReduced - ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P04AtanReduced * ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (517202539460685661699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P04AtanRatio = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hInt35 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517202539460685661699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 517202539460685661699 = (27732183387500000000 : Int) * 517202539460685661699 := rfl
  have hBridge38 : ((q11EdgeS001G010082P04AtanReduced - ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P04AtanReduced * ((q11EdgeS001G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P04AtanDown_exact : rdn q11EdgeS001G010082P04AtanRatio = q11EdgeS001G010082P04AtanDown := by
  have hBridge1 : q11EdgeS001G010082P04AtanRatio = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hInt2 : 0 < (517202539460685661699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58955352636 : Int) * 517202539460685661699 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33242327386456111436 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((58955352636 : Int)+1) * 517202539460685661699 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483960212074229550262 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P04AtanRatio) = N3.frac (58955352636) 1099511627776 := root129_rdn_cert (58955352636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58955352636 : Int) * 274877906944 = (14738838159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P04AtanRatio) = q11EdgeS001G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P04AtanUp_exact : rup q11EdgeS001G010082P04AtanRatio = q11EdgeS001G010082P04AtanUp := by
  have hBridge1 : q11EdgeS001G010082P04AtanRatio = N3.frac (27732183387500000000) (517202539460685661699) := rfl
  have hInt2 : 0 < (517202539460685661699 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58955352637 : Int)-1) * 517202539460685661699 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33242327386456111435 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (58955352637 : Int) * 517202539460685661699 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483960212074229550263 rfl
  have hBridge5 : (rup q11EdgeS001G010082P04AtanRatio) = N3.frac (58955352637) 1099511627776 := root129_rup_cert (58955352637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P04AtanUp = N3.frac (58955352637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58955352637 : Int) * 1099511627776 = (58955352637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P04AtanRatio) = q11EdgeS001G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P04AtanH0 : Rat := ((947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G010082P04AtanH1 : Rat := ((12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G010082P04AtanH2 : Rat := ((33146596388043901557082261212100724057349884889967360602216861765213437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G010082P04AtanH3 : Rat := ((62658800592858594258325460216086417766097355335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G010082P04AtanH4 : Rat := ((829181400832562807026967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P04AtanP1 : Rat := ((217233350277194509281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G010082P04AtanP2 : Rat := ((47190328472654283782272238675534395136961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G010082P04AtanP3 : Rat := ((10251313154795973401660275440075369542639812889777057180635041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G010082P04AtanP4 : Rat := ((2226927101357005587983087034518245139518602779446227223806314990495757565948315521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G010082P04AtanP5 : Rat := ((483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G010082P04AtanP6 : Rat := ((105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G010082P04AtanH6_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 6 0 = q11EdgeS001G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P04AtanH5_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 5 1 = q11EdgeS001G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-217233350277194509281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH6)) = q11EdgeS001G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 5 0 q11EdgeS001G010082P04AtanH6 q11EdgeS001G010082P04AtanH5 q11EdgeS001G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a71a6efc93aa619 : q11EdgeS001G010082P04AtanH4 = N3.frac (829181400832562807026967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanH4_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 4 2 = q11EdgeS001G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH4 = N3.frac (829181400832562807026967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a71a6efc93aa619
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217233350277194509281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-217233350277194509281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH5) = N3.frac (-217233350277194509281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-217233350277194509281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829181400832562807026967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH5)) = N3.frac (829181400832562807026967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829181400832562807026967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829181400832562807026967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH5)) = q11EdgeS001G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 4 1 q11EdgeS001G010082P04AtanH5 q11EdgeS001G010082P04AtanH4 q11EdgeS001G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9dffdc055510987f : q11EdgeS001G010082P04AtanH3 = N3.frac (62658800592858594258325460216086417766097355335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanH3_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 3 3 = q11EdgeS001G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH3 = N3.frac (62658800592858594258325460216086417766097355335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9dffdc055510987f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH4 = N3.frac (829181400832562807026967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a71a6efc93aa619
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217233350277194509281 : Int) * (829181400832562807026967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-20013983743377215462731777098766890677642303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH4) = N3.frac (-20013983743377215462731777098766890677642303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-20013983743377215462731777098766890677642303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62658800592858594258325460216086417766097355335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH4)) = N3.frac (62658800592858594258325460216086417766097355335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62658800592858594258325460216086417766097355335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62658800592858594258325460216086417766097355335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH4)) = q11EdgeS001G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 3 2 q11EdgeS001G010082P04AtanH4 q11EdgeS001G010082P04AtanH3 q11EdgeS001G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dff486a5d653028d : q11EdgeS001G010082P04AtanH2 = N3.frac (33146596388043901557082261212100724057349884889967360602216861765213437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanH2_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 2 4 = q11EdgeS001G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH2 = N3.frac (33146596388043901557082261212100724057349884889967360602216861765213437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dff486a5d653028d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH3 = N3.frac (62658800592858594258325460216086417766097355335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9dffdc055510987f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-217233350277194509281 : Int) * (62658800592858594258325460216086417766097355335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-13611581177137333989500275021492186514215407720524938900557212364135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH3) = N3.frac (-13611581177137333989500275021492186514215407720524938900557212364135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-13611581177137333989500275021492186514215407720524938900557212364135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33146596388043901557082261212100724057349884889967360602216861765213437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH3)) = N3.frac (33146596388043901557082261212100724057349884889967360602216861765213437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33146596388043901557082261212100724057349884889967360602216861765213437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33146596388043901557082261212100724057349884889967360602216861765213437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH3)) = q11EdgeS001G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 2 3 q11EdgeS001G010082P04AtanH3 q11EdgeS001G010082P04AtanH2 q11EdgeS001G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bf4a4e0561c2ebb : q11EdgeS001G010082P04AtanH1 = N3.frac (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanH1_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 1 5 = q11EdgeS001G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH1 = N3.frac (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6bf4a4e0561c2ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH2 = N3.frac (33146596388043901557082261212100724057349884889967360602216861765213437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_dff486a5d653028d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-217233350277194509281 : Int) * (33146596388043901557082261212100724057349884889967360602216861765213437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-7200546183660731202434392176279790031241828080983883777673925509982504022276100105442408797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH2) = N3.frac (-7200546183660731202434392176279790031241828080983883777673925509982504022276100105442408797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-7200546183660731202434392176279790031241828080983883777673925509982504022276100105442408797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH2)) = N3.frac (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH2)) = q11EdgeS001G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 1 4 q11EdgeS001G010082P04AtanH2 q11EdgeS001G010082P04AtanH1 q11EdgeS001G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98bf1e692d4bb6d4 : q11EdgeS001G010082P04AtanH0 = N3.frac (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanH0_exact : hsum (-q11EdgeS001G010082P04AtanDown ^ 2) 0 6 = q11EdgeS001G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge8 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (-217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P04AtanH0 = N3.frac (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98bf1e692d4bb6d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P04AtanH1 = N3.frac (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6bf4a4e0561c2ebb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-217233350277194509281 : Int) * (12526539975669452097806322264072930101983319820739215652585603391493041294475325809773400609769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-907060748765293891138506163439235588979572988265219638380231518665565124345804809848965169851631443993848043255363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH1) = N3.frac (-907060748765293891138506163439235588979572988265219638380231518665565124345804809848965169851631443993848043255363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-907060748765293891138506163439235588979572988265219638380231518665565124345804809848965169851631443993848043255363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH1)) = N3.frac (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P04AtanDown ^ 2)) * q11EdgeS001G010082P04AtanH1)) = q11EdgeS001G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P04AtanDown ^ 2) 0 5 q11EdgeS001G010082P04AtanH1 q11EdgeS001G010082P04AtanH0 q11EdgeS001G010082P04AtanH1_exact hBridge33
theorem q11EdgeS001G010082P04AtanP0_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_940ce351c3a5a2a2 : q11EdgeS001G010082P04AtanP1 = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP1_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP1 = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_940ce351c3a5a2a2
  have hBridge2 : q11EdgeS001G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP0 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217233350277194509281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (217233350277194509281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP0 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 0 q11EdgeS001G010082P04AtanP0 q11EdgeS001G010082P04AtanP1 q11EdgeS001G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac574e663e1d88b6 : q11EdgeS001G010082P04AtanP2 = N3.frac (47190328472654283782272238675534395136961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP2_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP2 = N3.frac (47190328472654283782272238675534395136961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ac574e663e1d88b6
  have hBridge2 : q11EdgeS001G010082P04AtanP1 = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_940ce351c3a5a2a2
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217233350277194509281 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (47190328472654283782272238675534395136961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP1 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (47190328472654283782272238675534395136961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47190328472654283782272238675534395136961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (47190328472654283782272238675534395136961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP1 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 1 q11EdgeS001G010082P04AtanP1 q11EdgeS001G010082P04AtanP2 q11EdgeS001G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_317526d7719cc462 : q11EdgeS001G010082P04AtanP3 = N3.frac (10251313154795973401660275440075369542639812889777057180635041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP3_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP3 = N3.frac (10251313154795973401660275440075369542639812889777057180635041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_317526d7719cc462
  have hBridge2 : q11EdgeS001G010082P04AtanP2 = N3.frac (47190328472654283782272238675534395136961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ac574e663e1d88b6
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47190328472654283782272238675534395136961 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10251313154795973401660275440075369542639812889777057180635041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP2 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (10251313154795973401660275440075369542639812889777057180635041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10251313154795973401660275440075369542639812889777057180635041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10251313154795973401660275440075369542639812889777057180635041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP2 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 2 q11EdgeS001G010082P04AtanP2 q11EdgeS001G010082P04AtanP3 q11EdgeS001G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63760e7d9342bacd : q11EdgeS001G010082P04AtanP4 = N3.frac (2226927101357005587983087034518245139518602779446227223806314990495757565948315521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP4_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP4 = N3.frac (2226927101357005587983087034518245139518602779446227223806314990495757565948315521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63760e7d9342bacd
  have hBridge2 : q11EdgeS001G010082P04AtanP3 = N3.frac (10251313154795973401660275440075369542639812889777057180635041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_317526d7719cc462
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10251313154795973401660275440075369542639812889777057180635041 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2226927101357005587983087034518245139518602779446227223806314990495757565948315521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP3 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (2226927101357005587983087034518245139518602779446227223806314990495757565948315521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2226927101357005587983087034518245139518602779446227223806314990495757565948315521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2226927101357005587983087034518245139518602779446227223806314990495757565948315521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP3 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 3 q11EdgeS001G010082P04AtanP3 q11EdgeS001G010082P04AtanP4 q11EdgeS001G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8818a4b251843a0d : q11EdgeS001G010082P04AtanP5 = N3.frac (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP5_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP5 = N3.frac (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8818a4b251843a0d
  have hBridge2 : q11EdgeS001G010082P04AtanP4 = N3.frac (2226927101357005587983087034518245139518602779446227223806314990495757565948315521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63760e7d9342bacd
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2226927101357005587983087034518245139518602779446227223806314990495757565948315521 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP4 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP4 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 4 q11EdgeS001G010082P04AtanP4 q11EdgeS001G010082P04AtanP5 q11EdgeS001G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bba37fa83ecf1daf : q11EdgeS001G010082P04AtanP6 = N3.frac (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanP6_exact : (q11EdgeS001G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P04AtanP6 = N3.frac (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bba37fa83ecf1daf
  have hBridge2 : q11EdgeS001G010082P04AtanP5 = N3.frac (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8818a4b251843a0d
  have hBridge3 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14738838159 : Int) * (14738838159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217233350277194509281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P04AtanDown ^ 2) = (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanDown) := pow_two q11EdgeS001G010082P04AtanDown
  have hBridge10 : (q11EdgeS001G010082P04AtanDown ^ 2) = N3.frac (217233350277194509281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (483762835050863834911500653002510708839641938788537562708005184770426021618184204889211666252150850401 : Int) * (217233350277194509281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P04AtanP5 * (q11EdgeS001G010082P04AtanDown ^ 2)) = N3.frac (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P04AtanP5 * (q11EdgeS001G010082P04AtanDown ^ 2)) = q11EdgeS001G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P04AtanDown ^ 2) 5 q11EdgeS001G010082P04AtanP5 q11EdgeS001G010082P04AtanP6 q11EdgeS001G010082P04AtanP5_exact hBridge19
def q11EdgeS001G010082P04AtanSeries : QI := ⟨((13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Rat) / (5005 * 2 ^ 494)), ((13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G010082P04AtanShifted : QI := ⟨((13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Rat) / (5005 * 2 ^ 494)), ((13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G010082P04AtanPositive : QI := ⟨((7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G010082P04AtanValue : QI := ⟨((417052469081 : Rat) / 274877906944), ((834104938163 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_77ce8aaed0cf2d0e : q11EdgeS001G010082P04AtanSeries.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86f2b75935cec573 : q11EdgeS001G010082P04AtanSeries.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanSeries_exact : atser q11EdgeS001G010082P04AtanRatio = q11EdgeS001G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P04AtanRatio q11EdgeS001G010082P04AtanDown q11EdgeS001G010082P04AtanUp q11EdgeS001G010082P04AtanH0 q11EdgeS001G010082P04AtanP6 q11EdgeS001G010082P04AtanSeries
    q11EdgeS001G010082P04AtanDown_exact q11EdgeS001G010082P04AtanUp_exact q11EdgeS001G010082P04AtanH0_exact q11EdgeS001G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04AtanDown = N3.frac (14738838159) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G010082P04AtanUp = N3.frac (58955352637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P04AtanH0 = N3.frac (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98bf1e692d4bb6d4
  have hBridge7 : q11EdgeS001G010082P04AtanP6 = N3.frac (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_bba37fa83ecf1daf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14738838159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14738838159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14738838159 : Int) * (947203713351976862154325896246266471595751653207309590809125578520997115002305825527306816588316651162915637973502397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (13960682234698614374005261466516347132837754088579229334744215762128223061324896474269866004832695651735072730661686559781567123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) = N3.frac (13960682234698614374005261466516347132837754088579229334744215762128223061324896474269866004832695651735072730661686559781567123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14738838159 : Int) * (105089421397692972921981787772366179264452046361280972490131147427529888286132551448935497339566862735663376737692037071681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) = N3.frac (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat)) = N3.frac (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13960682234698614374005261466516347132837754088579229334744215762128223061324896474269866004832695651735072730661686559781567123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) - ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat))) = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13960682234698614374005261466516347132837754088579229334744215762128223061324896474269866004832695651735072730661686559781567123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1548895974203548303868658903522390248663940373135285097458174206619332204584657559827601248118051057020310507240288329582534541075279 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13712911235531962946737265590594549092612366952760681305946699883673296970432088295830070959722931176194309066514743591603188555943678616874523720636879 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) + ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat))) = N3.frac (13712911235531962946737265590594549092612366952760681305946699883673296970432088295830070959722931176194309066514743591603188555943678616874523720636879) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58955352637 : Int) * 274877906944 - (14738838159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G010082P04AtanUp - q11EdgeS001G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((13712911235531962946737265590594549092612366952760681305946699883673296970432088295830070959722931176194309066514743591603188555943678616874523720636879 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) + ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P04AtanUp - q11EdgeS001G010082P04AtanDown)) = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P04AtanSeries.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77ce8aaed0cf2d0e
  have hBridge52 : q11EdgeS001G010082P04AtanSeries.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86f2b75935cec573
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) - ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat))) = q11EdgeS001G010082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanH0) + ((q11EdgeS001G010082P04AtanDown * q11EdgeS001G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P04AtanUp - q11EdgeS001G010082P04AtanDown)) = q11EdgeS001G010082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63d3034e263dc980 : q11EdgeS001G010082P04AtanShifted.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44c9a6551c8a7afb : q11EdgeS001G010082P04AtanShifted.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanShifted_exact : atanS q11EdgeS001G010082P04AtanReduced = q11EdgeS001G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P04AtanReduced q11EdgeS001G010082P04AtanRatio q11EdgeS001G010082P04AtanIndex q11EdgeS001G010082P04AtanSeries q11EdgeS001G010082P04AtanShifted
    q11EdgeS001G010082P04AtanIndex_exact q11EdgeS001G010082P04AtanRatio_exact q11EdgeS001G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04AtanSeries.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77ce8aaed0cf2d0e
  have hBridge5 : q11EdgeS001G010082P04AtanSeries.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86f2b75935cec573
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P04AtanSeries.lo) = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P04AtanSeries.hi) = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P04AtanShifted.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63d3034e263dc980
  have hBridge17 : q11EdgeS001G010082P04AtanShifted.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44c9a6551c8a7afb
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P04AtanSeries.lo) = q11EdgeS001G010082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P04AtanSeries.hi) = q11EdgeS001G010082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e54091a398a69050 : q11EdgeS001G010082P04AtanPositive.lo = N3.frac (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63286bde9af85703 : q11EdgeS001G010082P04AtanPositive.hi = N3.frac (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P04AtanPositive_exact : atanP q11EdgeS001G010082P04AtanMagnitude = q11EdgeS001G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P04AtanMagnitude q11EdgeS001G010082P04AtanReduced q11EdgeS001G010082P04AtanShifted q11EdgeS001G010082P04AtanPositive
    q11EdgeS001G010082P04AtanReduced_exact q11EdgeS001G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04AtanMagnitude = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (517202539460685661699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489470356073185661698 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P04AtanShifted.lo = N3.frac (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63d3034e263dc980
  have hBridge24 : q11EdgeS001G010082P04AtanShifted.hi = N3.frac (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44c9a6551c8a7afb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13712911235764783926903634389775308494755052565204839706602061604742663911033630672598554582522776693558941811835167042524107738059348420468201567246799 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P04AtanShifted.hi) = N3.frac (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (13712911235531961754087365453862355113745011240520189834712612569503771927637949198944273429536610108941348015615429685964097980921664838322927092672049 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P04AtanShifted.lo) = N3.frac (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P04AtanPositive.lo = N3.frac (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e54091a398a69050
  have hBridge46 : q11EdgeS001G010082P04AtanPositive.hi = N3.frac (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63286bde9af85703
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P04AtanShifted.hi) = q11EdgeS001G010082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P04AtanShifted.lo) = q11EdgeS001G010082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P04AtanValue_exact : atanI q11EdgeS001G010082P04AtanArgument = q11EdgeS001G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P04AtanArgument q11EdgeS001G010082P04AtanMagnitude q11EdgeS001G010082P04AtanPositive q11EdgeS001G010082P04AtanValue
    q11EdgeS001G010082P04AtanMagnitude_exact q11EdgeS001G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04AtanArgument = N3.frac (517202539460685661699) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (517202539460685661699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517202539460685661699 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P04AtanPositive.lo = N3.frac (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e54091a398a69050
  have hBridge10 : q11EdgeS001G010082P04AtanPositive.hi = N3.frac (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_63286bde9af85703
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668209876324 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4274991076370781280882345814175021485931683671437337304592763447459110352258186574769434182077701765138279137203206567692355677417233705583070319405709442032894738432 rfl
  have hInt13 : (7408032579978454568579236430265618922853318117120573186472887323379331069823491747467693091679472199392875624244791756987850073227456419463997205663124495659763587757 : Int) * 1099511627776 < ((1668209876324 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 607618765607825318512933603048352689153233111074594136047886734704947632989603090449982082245041146003887672253868478430055922043653128153799158994290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P04AtanPositive.lo) = N3.frac (1668209876324) 1099511627776 := root129_rdn_cert (1668209876324 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668209876326 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4275016114894446472109365879218547198705499317466114468271212815119824315711598783229711217951871848224399357826951123667363148396828694269578994038469607343075098623 rfl
  have hInt17 : (7408032579982895299133744941052220813978080031416403990756847846226958704615266193478425665560067657587930106769937449322186581658624004131889431708805966876787778899 : Int) * 1099511627776 ≤ (1668209876326 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 607593727084160127285913538004826976379417465045816972369437367044233669536190881989705046370871062917767451630123922455048451064058139467290484361530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G010082P04AtanPositive.hi) = N3.frac (1668209876326) 1099511627776 := root129_rup_cert (1668209876326 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P04AtanValue.lo = N3.frac (417052469081) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G010082P04AtanValue.hi = N3.frac (834104938163) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668209876324 : Int) * 274877906944 = (417052469081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P04AtanPositive.lo) = q11EdgeS001G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668209876326 : Int) * 549755813888 = (834104938163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P04AtanPositive.hi) = q11EdgeS001G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P04 : EV := ⟨⟨((-753847097561 : Rat) / 1099511627776), ((-11778860879 : Rat) / 17179869184)⟩, ⟨((553895401369 : Rat) / 1099511627776), ((276947701079 : Rat) / 549755813888)⟩, ⟨((417052469081 : Rat) / 274877906944), ((834104938163 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082P04AtU_exact : edge q11EdgeS001G010082P04U q11EdgeS001G010082Y = q11EdgeS001G010082P04 := by
  refine q11Edge082_exact q11EdgeS001G010082P04U q11EdgeS001G010082Y q11EdgeS001G010082P04LogArgument q11EdgeS001G010082P04AtanArgument q11EdgeS001G010082P04LogValue q11EdgeS001G010082P04AtanValue q11EdgeS001G010082P04
    q11EdgeS001G010082P04LogArgument_exact q11EdgeS001G010082P04AtanArgument_exact q11EdgeS001G010082P04LogValue_exact q11EdgeS001G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P04U = N3.frac (517202539460685661699) (312969296311169005000) := rfl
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
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (517202539460685661699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517202539460685661699 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P04LogValue.lo = N3.frac (553895401369) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G010082P04LogValue.hi = N3.frac (276947701079) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (553895401369 : Int) * (1099511627776 : Int) = (553895401369 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) = N3.frac (553895401369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (276947701079 : Int) * (549755813888 : Int) = (276947701079 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) = N3.frac (276947701079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P04AtanValue.lo = N3.frac (417052469081) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G010082P04AtanValue.hi = N3.frac (834104938163) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((553895401369 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545616226407 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545616226407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517202539460685661699 : Int) * (-545616226407 : Int) * (344113380431002704896988282880000 : Int) = (-282194097868656819669020192285493 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-282194097868656819669020192285493) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (417052469081 : Int) * (537677156923441726401544192 : Int) = (72286097217274784949296875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.lo) = N3.frac (72286097217274784949296875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-282194097868656819669020192285493 : Int) * 537677156923441726401544192 + (72286097217274784949296875 : Int) * 344113380431002704896988282880000) * (344113380431002704896988282880000 : Int) = (-235930995649600957301470192285493 : Int) * 344113380431002704896988282880000 * 537677156923441726401544192 := rfl
  have hBridge57 : ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.lo)) = N3.frac (-235930995649600957301470192285493) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((276947701079 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272808112809 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272808112809) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517202539460685661699 : Int) * (-272808112809 : Int) * (172056690215501352448494141440000 : Int) = (-141097048730292008017269602602491 : Int) * 312969296311169005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141097048730292008017269602602491) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (834104938163 : Int) * (1075354313846883452803088384 : Int) = (144572194434722896044765625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.hi) = N3.frac (144572194434722896044765625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-141097048730292008017269602602491 : Int) * 1075354313846883452803088384 + (144572194434722896044765625 : Int) * 172056690215501352448494141440000) * (172056690215501352448494141440000 : Int) = (-117965497620736344650107102602491 : Int) * 172056690215501352448494141440000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.hi)) = N3.frac (-117965497620736344650107102602491) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344113380431002704896988282880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-753847097561 : Int) * 344113380431002704896988282880000 ≤ (-235930995649600957301470192285493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310481220147455061547099915026432 rfl
  have hInt80 : (-235930995649600957301470192285493 : Int) * 1099511627776 < ((-753847097561 : Int)+1) * 344113380431002704896988282880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33632160283547643349888367853567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.lo))) = N3.frac (-753847097561) 1099511627776 := root129_rdn_cert (-753847097561 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172056690215501352448494141440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-753847096256 : Int)-1) * 172056690215501352448494141440000 < (-117965497620736344650107102602491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164204714790236121616327307689983 rfl
  have hInt84 : (-117965497620736344650107102602491 : Int) * 1099511627776 ≤ (-753847096256 : Int) * 172056690215501352448494141440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7851975425265230832166833750016 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.hi))) = N3.frac (-753847096256) 1099511627776 := root129_rup_cert (-753847096256 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P04.g.lo = N3.frac (-753847097561) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-753847097561 : Int) * 1099511627776 = (-753847097561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.lo))) = q11EdgeS001G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P04.g.hi = N3.frac (-11778860879) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-753847096256 : Int) * 17179869184 = (-11778860879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P04AtanValue.hi))) = q11EdgeS001G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P04.l.lo = N3.frac (553895401369) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553895401369 : Int) * 1099511627776 = (553895401369 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.lo) = q11EdgeS001G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P04.l.hi = N3.frac (276947701079) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (276947701079 : Int) * 549755813888 = (276947701079 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P04LogValue.hi) = q11EdgeS001G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P04.a.lo = N3.frac (417052469081) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417052469081 : Int) * 274877906944 = (417052469081 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G010082P04AtanValue.lo = q11EdgeS001G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P04.a.hi = N3.frac (834104938163) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834104938163 : Int) * 549755813888 = (834104938163 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082P04AtanValue.hi = q11EdgeS001G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P04_exact : edge (q11EdgeS001G010082X - pinnedEdge 4) q11EdgeS001G010082Y = q11EdgeS001G010082P04 := by
  rw [q11EdgeS001G010082P04U_exact]
  exact q11EdgeS001G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
