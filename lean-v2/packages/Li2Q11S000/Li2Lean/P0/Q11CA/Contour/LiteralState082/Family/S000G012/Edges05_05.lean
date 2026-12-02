/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082P05U : Rat := ((957066100022033075653 : Rat) / 625057452182956422500)
def q11EdgeS000G012082P05LogArgument : Rat := ((916163822931785329093085033022730821376409 : Rat) / 390696818529448854583243992533998506250000)
def q11EdgeS000G012082P05AtanArgument : Rat := ((957066100022033075653 : Rat) / 13722358412500000000)
theorem q11EdgeS000G012082P05U_exact : q11EdgeS000G012082X - pinnedEdge 5 = q11EdgeS000G012082P05U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (28 : Int) * 1250114904365912845000) * (625057452182956422500 : Int) = (957066100022033075653 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 5) = N3.frac (957066100022033075653) (625057452182956422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P05U = N3.frac (957066100022033075653) (625057452182956422500) := rfl
  have hInt9 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957066100022033075653 : Int) * 625057452182956422500 = (957066100022033075653 : Int) * 625057452182956422500 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 5) = q11EdgeS000G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P05LogArgument_exact : q11EdgeS000G012082P05U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P05LogArgument := by
  have hBridge1 : q11EdgeS000G012082P05U = N3.frac (957066100022033075653) (625057452182956422500) := rfl
  have hInt2 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957066100022033075653 : Int) * (957066100022033075653 : Int) * (390696818529448854583243992533998506250000 : Int) = (915975519811384219572928783022730821376409 : Int) * 625057452182956422500 * 625057452182956422500 := rfl
  have hBridge6 : (q11EdgeS000G012082P05U * q11EdgeS000G012082P05U) = N3.frac (915975519811384219572928783022730821376409) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05U ^ 2) = (q11EdgeS000G012082P05U * q11EdgeS000G012082P05U) := pow_two q11EdgeS000G012082P05U
  have hBridge8 : (q11EdgeS000G012082P05U ^ 2) = N3.frac (915975519811384219572928783022730821376409) (390696818529448854583243992533998506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915975519811384219572928783022730821376409 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 390696818529448854583243992533998506250000) * (390696818529448854583243992533998506250000 : Int) = (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P05U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P05LogArgument = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := rfl
  have hInt23 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 = (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P05U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P05AtanArgument_exact : q11EdgeS000G012082P05U / q11EdgeS000G012082Y = q11EdgeS000G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P05U = N3.frac (957066100022033075653) (625057452182956422500) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957066100022033075653 : Int) * 250022980873182569 * (13722358412500000000 : Int) = (957066100022033075653 : Int) * 625057452182956422500 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P05U / q11EdgeS000G012082Y) = N3.frac (957066100022033075653) (13722358412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P05AtanArgument = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hInt10 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957066100022033075653 : Int) * 13722358412500000000 = (957066100022033075653 : Int) * 13722358412500000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P05U / q11EdgeS000G012082Y) = q11EdgeS000G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P05LogK : Int := 1
def q11EdgeS000G012082P05LogDown : Rat := ((1289148936575 : Rat) / 1099511627776)
def q11EdgeS000G012082P05LogUp : Rat := ((10071476067 : Rat) / 8589934592)
def q11EdgeS000G012082P05LogY : Rat := ((189637308799 : Rat) / 2388660564351)
theorem q11EdgeS000G012082P05LogK_exact : logRed q11EdgeS000G012082P05LogArgument = q11EdgeS000G012082P05LogK := by
  have hBridge1 : q11EdgeS000G012082P05LogArgument = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := rfl
  have hInt2 : (390696818529448854583243992533998506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (126252060795504664331522970520046989454489 : Int) * 916163822931785329093085033022730821376409 + (-296054549680719410126344200800153204199927 : Int) * 390696818529448854583243992533998506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P05LogArgument.num = (916163822931785329093085033022730821376409 : Int) ∧ q11EdgeS000G012082P05LogArgument.den = (390696818529448854583243992533998506250000 : Nat) := N3.canonical hInt2 (126252060795504664331522970520046989454489) (-296054549680719410126344200800153204199927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916163822931785329093085033022730821376409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916163822931785329093085033022730821376409 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916163822931785329093085033022730821376409 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390696818529448854583243992533998506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390696818529448854583243992533998506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390696818529448854583243992533998506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781393637058897709166487985067997012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916163822931785329093085033022730821376409 : Int) * 1 * (781393637058897709166487985067997012500000 : Int) = (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (916163822931785329093085033022730821376409) (781393637058897709166487985067997012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781393637058897709166487985067997012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781393637058897709166487985067997012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916163822931785329093085033022730821376409 : Int) * 3 ≤ (4 : Int) * 781393637058897709166487985067997012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377083079440234849386696841203795585870773 rfl
  have hBridge42 : (q11EdgeS000G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781393637058897709166487985067997012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781393637058897709166487985067997012499999 rfl
  have hInt45 : (2 : Int) * 781393637058897709166487985067997012500000 ≤ (916163822931785329093085033022730821376409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185704194677560568946279128932198439129227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G012082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916163822931785329093085033022730821376409 : Int) - (Nat.log2 390696818529448854583243992533998506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G012082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G012082P05LogDown_exact : rdn (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK) = q11EdgeS000G012082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogArgument = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := rfl
  have hInt10 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781393637058897709166487985067997012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916163822931785329093085033022730821376409 : Int) * 1 * (781393637058897709166487985067997012500000 : Int) = (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK) = N3.frac (916163822931785329093085033022730821376409) (781393637058897709166487985067997012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781393637058897709166487985067997012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289148936575 : Int) * 781393637058897709166487985067997012500000 ≤ (916163822931785329093085033022730821376409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260831387252158906482651290608974208036384 rfl
  have hInt18 : (916163822931785329093085033022730821376409 : Int) * 1099511627776 < ((1289148936575 : Int)+1) * 781393637058897709166487985067997012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520562249806738802683836694459022804463615 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK)) = N3.frac (1289148936575) 1099511627776 := root129_rdn_cert (1289148936575 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P05LogDown = N3.frac (1289148936575) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289148936575 : Int) * 1099511627776 = (1289148936575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK)) = q11EdgeS000G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P05LogUp_exact : rup (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK) = q11EdgeS000G012082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogArgument = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := rfl
  have hInt10 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781393637058897709166487985067997012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916163822931785329093085033022730821376409 : Int) * 1 * (781393637058897709166487985067997012500000 : Int) = (916163822931785329093085033022730821376409 : Int) * 390696818529448854583243992533998506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK) = N3.frac (916163822931785329093085033022730821376409) (781393637058897709166487985067997012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781393637058897709166487985067997012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289148936576 : Int)-1) * 781393637058897709166487985067997012500000 < (916163822931785329093085033022730821376409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260831387252158906482651290608974208036383 rfl
  have hInt18 : (916163822931785329093085033022730821376409 : Int) * 1099511627776 ≤ (1289148936576 : Int) * 781393637058897709166487985067997012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520562249806738802683836694459022804463616 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK)) = N3.frac (1289148936576) 1099511627776 := root129_rup_cert (1289148936576 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P05LogUp = N3.frac (10071476067) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289148936576 : Int) * 8589934592 = (10071476067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P05LogArgument / pow2z q11EdgeS000G012082P05LogK)) = q11EdgeS000G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P05LogY_exact : logCoordinate q11EdgeS000G012082P05LogDown = q11EdgeS000G012082P05LogY := by
  have hBridge1 : q11EdgeS000G012082P05LogDown = N3.frac (1289148936575) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289148936575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189637308799 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P05LogDown - (1 : Rat)) = N3.frac (189637308799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289148936575 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388660564351 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P05LogDown + (1 : Rat)) = N3.frac (2388660564351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189637308799 : Int) * 1099511627776 * (2388660564351 : Int) = (189637308799 : Int) * 1099511627776 * (2388660564351 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P05LogDown - (1 : Rat)) / (q11EdgeS000G012082P05LogDown + (1 : Rat))) = N3.frac (189637308799) (2388660564351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P05LogDown = ((q11EdgeS000G012082P05LogDown - (1 : Rat)) / (q11EdgeS000G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P05LogDown = N3.frac (189637308799) (2388660564351) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt23 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189637308799 : Int) * 2388660564351 = (189637308799 : Int) * 2388660564351 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P05LogDown = q11EdgeS000G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P05LogH0 : Rat := ((777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804 : Rat) / 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795)
def q11EdgeS000G012082P05LogH1 : Rat := ((45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409 : Rat) / 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795)
def q11EdgeS000G012082P05LogH2 : Rat := ((4789128920598987834323587352799111796314799243209211969990390184177155648544 : Rat) / 23837796750287117569976117311636110376683399464851855868222124109263320778795)
def q11EdgeS000G012082P05LogH3 : Rat := ((119956538988771422045556706873762301310618163341757 : Rat) / 835578446449977718633703424844191060698827502254959)
def q11EdgeS000G012082P05LogH4 : Rat := ((2336531592168102276961660 : Rat) / 20920897402847338644187737)
def q11EdgeS000G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P05LogP1 : Rat := ((35962308888527282822401 : Rat) / 5705699291685637812051201)
def q11EdgeS000G012082P05LogP2 : Rat := ((1293287660593848412005320442774975164507404801 : Rat) / 32555004407141989037676756812111340027227045542401)
def q11EdgeS000G012082P05LogP3 : Rat := ((46509610331996810473037932200915101997838717730090314972335097747201 : Rat) / 185749065586652864181632082947813847091039476349494980791341226825428473601)
def q11EdgeS000G012082P05LogP4 : Rat := ((1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601 : Rat) / 1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801)
def q11EdgeS000G012082P05LogP5 : Rat := ((60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001 : Rat) / 6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001)
def q11EdgeS000G012082P05LogP6 : Rat := ((2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401 : Rat) / 34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201)
theorem q11EdgeS000G012082P05LogH6_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 6 0 = q11EdgeS000G012082P05LogH6 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P05LogH5_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 5 1 = q11EdgeS000G012082P05LogH5 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705699291685637812051201 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH6)) = q11EdgeS000G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 5 0 q11EdgeS000G012082P05LogH6 q11EdgeS000G012082P05LogH5 q11EdgeS000G012082P05LogH6_exact hBridge32
theorem q11EdgeS000G012082P05LogH4_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 4 2 = q11EdgeS000G012082P05LogH4 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH4 = N3.frac (2336531592168102276961660) (20920897402847338644187737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62762692208542015932563211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (1 : Int) * (62762692208542015932563211 : Int) = (35962308888527282822401 : Int) * 5705699291685637812051201 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH5) = N3.frac (35962308888527282822401) (62762692208542015932563211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62762692208542015932563211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20920897402847338644187737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62762692208542015932563211 + (35962308888527282822401 : Int) * 9) * (20920897402847338644187737 : Int) = (2336531592168102276961660 : Int) * 9 * 62762692208542015932563211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH5)) = N3.frac (2336531592168102276961660) (20920897402847338644187737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20920897402847338644187737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20920897402847338644187737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2336531592168102276961660 : Int) * 20920897402847338644187737 = (2336531592168102276961660 : Int) * 20920897402847338644187737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH5)) = q11EdgeS000G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 4 1 q11EdgeS000G012082P05LogH5 q11EdgeS000G012082P05LogH4 q11EdgeS000G012082P05LogH5_exact hBridge32
theorem q11EdgeS000G012082P05LogH3_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 3 3 = q11EdgeS000G012082P05LogH3 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH3 = N3.frac (119956538988771422045556706873762301310618163341757) (835578446449977718633703424844191060698827502254959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH4 = N3.frac (2336531592168102276961660) (20920897402847338644187737) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20920897402847338644187737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119368349492853959804814774977741580099832500322137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (2336531592168102276961660 : Int) * (119368349492853959804814774977741580099832500322137 : Int) = (84027070845351748677418842288674458683666145660 : Int) * 5705699291685637812051201 * 20920897402847338644187737 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH4) = N3.frac (84027070845351748677418842288674458683666145660) (119368349492853959804814774977741580099832500322137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119368349492853959804814774977741580099832500322137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (835578446449977718633703424844191060698827502254959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119368349492853959804814774977741580099832500322137 + (84027070845351748677418842288674458683666145660 : Int) * 7) * (835578446449977718633703424844191060698827502254959 : Int) = (119956538988771422045556706873762301310618163341757 : Int) * 7 * 119368349492853959804814774977741580099832500322137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH4)) = N3.frac (119956538988771422045556706873762301310618163341757) (835578446449977718633703424844191060698827502254959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (835578446449977718633703424844191060698827502254959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (835578446449977718633703424844191060698827502254959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119956538988771422045556706873762301310618163341757 : Int) * 835578446449977718633703424844191060698827502254959 = (119956538988771422045556706873762301310618163341757 : Int) * 835578446449977718633703424844191060698827502254959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH4)) = q11EdgeS000G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 3 2 q11EdgeS000G012082P05LogH4 q11EdgeS000G012082P05LogH3 q11EdgeS000G012082P05LogH4_exact hBridge32
theorem q11EdgeS000G012082P05LogH2_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 2 4 = q11EdgeS000G012082P05LogH2 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH2 = N3.frac (4789128920598987834323587352799111796314799243209211969990390184177155648544) (23837796750287117569976117311636110376683399464851855868222124109263320778795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH3 = N3.frac (119956538988771422045556706873762301310618163341757) (835578446449977718633703424844191060698827502254959) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (835578446449977718633703424844191060698827502254959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4767559350057423513995223462327222075336679892970371173644424821852664155759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (119956538988771422045556706873762301310618163341757 : Int) * (4767559350057423513995223462327222075336679892970371173644424821852664155759 : Int) = (4313914108312864065672778094377944195623870047768159269193072464898298557 : Int) * 5705699291685637812051201 * 835578446449977718633703424844191060698827502254959 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH3) = N3.frac (4313914108312864065672778094377944195623870047768159269193072464898298557) (4767559350057423513995223462327222075336679892970371173644424821852664155759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4767559350057423513995223462327222075336679892970371173644424821852664155759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23837796750287117569976117311636110376683399464851855868222124109263320778795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4767559350057423513995223462327222075336679892970371173644424821852664155759 + (4313914108312864065672778094377944195623870047768159269193072464898298557 : Int) * 5) * (23837796750287117569976117311636110376683399464851855868222124109263320778795 : Int) = (4789128920598987834323587352799111796314799243209211969990390184177155648544 : Int) * 5 * 4767559350057423513995223462327222075336679892970371173644424821852664155759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH3)) = N3.frac (4789128920598987834323587352799111796314799243209211969990390184177155648544) (23837796750287117569976117311636110376683399464851855868222124109263320778795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23837796750287117569976117311636110376683399464851855868222124109263320778795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23837796750287117569976117311636110376683399464851855868222124109263320778795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4789128920598987834323587352799111796314799243209211969990390184177155648544 : Int) * 23837796750287117569976117311636110376683399464851855868222124109263320778795 = (4789128920598987834323587352799111796314799243209211969990390184177155648544 : Int) * 23837796750287117569976117311636110376683399464851855868222124109263320778795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH3)) = q11EdgeS000G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 2 3 q11EdgeS000G012082P05LogH3 q11EdgeS000G012082P05LogH2 q11EdgeS000G012082P05LogH3_exact hBridge32
theorem q11EdgeS000G012082P05LogH1_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 1 5 = q11EdgeS000G012082P05LogH1 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH1 = N3.frac (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409) (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH2 = N3.frac (4789128920598987834323587352799111796314799243209211969990390184177155648544) (23837796750287117569976117311636110376683399464851855868222124109263320778795) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23837796750287117569976117311636110376683399464851855868222124109263320778795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (4789128920598987834323587352799111796314799243209211969990390184177155648544 : Int) * (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) = (172228133549560051892194705858397893553228534265525117647506450315481687795353472301224559926234144 : Int) * 5705699291685637812051201 * 23837796750287117569976117311636110376683399464851855868222124109263320778795 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH2) = N3.frac (172228133549560051892194705858397893553228534265525117647506450315481687795353472301224559926234144) (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 + (172228133549560051892194705858397893553228534265525117647506450315481687795353472301224559926234144 : Int) * 3) * (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) = (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409 : Int) * 3 * 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH2)) = N3.frac (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409) (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409 : Int) * 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 = (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409 : Int) * 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH2)) = q11EdgeS000G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 1 4 q11EdgeS000G012082P05LogH2 q11EdgeS000G012082P05LogH1 q11EdgeS000G012082P05LogH2_exact hBridge32
theorem q11EdgeS000G012082P05LogH0_exact : hsum (q11EdgeS000G012082P05LogY ^ 2) 0 6 = q11EdgeS000G012082P05LogH0 := by
  have hBridge1 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt2 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge6 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge8 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P05LogH0 = N3.frac (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804) (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P05LogH1 = N3.frac (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409) (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795) := rfl
  have hInt19 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35962308888527282822401 : Int) * (45509328144702695243037016081128935793135250967401457037830415469770412779946284306131401587837928409 : Int) * (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) = (1636620516049146574245937505612162371229624054910485883306535808397004177334194043811057093540310982865297554998854499490009 : Int) * 5705699291685637812051201 * 136011300033459405573434464125811613698746067299407795760548727058364793276452792501490531083735082795 := rfl
  have hBridge23 : ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH1) = N3.frac (1636620516049146574245937505612162371229624054910485883306535808397004177334194043811057093540310982865297554998854499490009) (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 + (1636620516049146574245937505612162371229624054910485883306535808397004177334194043811057093540310982865297554998854499490009 : Int) * 1) * (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) = (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804 : Int) * 1 * 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH1)) = N3.frac (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804) (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804 : Int) * 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 = (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804 : Int) * 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P05LogY ^ 2) * q11EdgeS000G012082P05LogH1)) = q11EdgeS000G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 0 5 q11EdgeS000G012082P05LogH1 q11EdgeS000G012082P05LogH0 q11EdgeS000G012082P05LogH1_exact hBridge32
theorem q11EdgeS000G012082P05LogP0_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P05LogP0 := by
  have hBridge1 : q11EdgeS000G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P05LogP1_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P05LogP1 := by
  have hBridge1 : q11EdgeS000G012082P05LogP1 = N3.frac (35962308888527282822401) (5705699291685637812051201) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35962308888527282822401 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 1 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP0 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35962308888527282822401 : Int) * 5705699291685637812051201 = (35962308888527282822401 : Int) * 5705699291685637812051201 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP0 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 0 q11EdgeS000G012082P05LogP0 q11EdgeS000G012082P05LogP1 q11EdgeS000G012082P05LogP0_exact hBridge19
theorem q11EdgeS000G012082P05LogP2_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P05LogP2 := by
  have hBridge1 : q11EdgeS000G012082P05LogP2 = N3.frac (1293287660593848412005320442774975164507404801) (32555004407141989037676756812111340027227045542401) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP1 = N3.frac (35962308888527282822401) (5705699291685637812051201) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32555004407141989037676756812111340027227045542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35962308888527282822401 : Int) * (35962308888527282822401 : Int) * (32555004407141989037676756812111340027227045542401 : Int) = (1293287660593848412005320442774975164507404801 : Int) * 5705699291685637812051201 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP1 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (1293287660593848412005320442774975164507404801) (32555004407141989037676756812111340027227045542401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32555004407141989037676756812111340027227045542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32555004407141989037676756812111340027227045542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1293287660593848412005320442774975164507404801 : Int) * 32555004407141989037676756812111340027227045542401 = (1293287660593848412005320442774975164507404801 : Int) * 32555004407141989037676756812111340027227045542401 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP1 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 1 q11EdgeS000G012082P05LogP1 q11EdgeS000G012082P05LogP2 q11EdgeS000G012082P05LogP1_exact hBridge19
theorem q11EdgeS000G012082P05LogP3_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P05LogP3 := by
  have hBridge1 : q11EdgeS000G012082P05LogP3 = N3.frac (46509610331996810473037932200915101997838717730090314972335097747201) (185749065586652864181632082947813847091039476349494980791341226825428473601) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP2 = N3.frac (1293287660593848412005320442774975164507404801) (32555004407141989037676756812111340027227045542401) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (32555004407141989037676756812111340027227045542401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185749065586652864181632082947813847091039476349494980791341226825428473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1293287660593848412005320442774975164507404801 : Int) * (35962308888527282822401 : Int) * (185749065586652864181632082947813847091039476349494980791341226825428473601 : Int) = (46509610331996810473037932200915101997838717730090314972335097747201 : Int) * 32555004407141989037676756812111340027227045542401 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP2 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (46509610331996810473037932200915101997838717730090314972335097747201) (185749065586652864181632082947813847091039476349494980791341226825428473601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185749065586652864181632082947813847091039476349494980791341226825428473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185749065586652864181632082947813847091039476349494980791341226825428473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46509610331996810473037932200915101997838717730090314972335097747201 : Int) * 185749065586652864181632082947813847091039476349494980791341226825428473601 = (46509610331996810473037932200915101997838717730090314972335097747201 : Int) * 185749065586652864181632082947813847091039476349494980791341226825428473601 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP2 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 2 q11EdgeS000G012082P05LogP2 q11EdgeS000G012082P05LogP3 q11EdgeS000G012082P05LogP2_exact hBridge19
theorem q11EdgeS000G012082P05LogP4_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P05LogP4 := by
  have hBridge1 : q11EdgeS000G012082P05LogP4 = N3.frac (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601) (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP3 = N3.frac (46509610331996810473037932200915101997838717730090314972335097747201) (185749065586652864181632082947813847091039476349494980791341226825428473601) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (185749065586652864181632082947813847091039476349494980791341226825428473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46509610331996810473037932200915101997838717730090314972335097747201 : Int) * (35962308888527282822401 : Int) * (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 : Int) = (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601 : Int) * 185749065586652864181632082947813847091039476349494980791341226825428473601 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP3 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601) (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601 : Int) * 1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 = (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601 : Int) * 1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP3 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 3 q11EdgeS000G012082P05LogP3 q11EdgeS000G012082P05LogP4 q11EdgeS000G012082P05LogP3_exact hBridge19
theorem q11EdgeS000G012082P05LogP5_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P05LogP5 := by
  have hBridge1 : q11EdgeS000G012082P05LogP5 = N3.frac (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001) (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP4 = N3.frac (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601) (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1672592973044309246666809502414463891113933272191755312059042741231763217996184360077849601 : Int) * (35962308888527282822401 : Int) * (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 : Int) = (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001 : Int) * 1059828311949034329143645175006324262587631693242138668264016055000245142413917863647978164288844801 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP4 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001) (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001 : Int) * 6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 = (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001 : Int) * 6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP4 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 4 q11EdgeS000G012082P05LogP4 q11EdgeS000G012082P05LogP5 q11EdgeS000G012082P05LogP4_exact hBridge19
theorem q11EdgeS000G012082P05LogP6_exact : (q11EdgeS000G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P05LogP6 := by
  have hBridge1 : q11EdgeS000G012082P05LogP6 = N3.frac (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401) (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201) := rfl
  have hBridge2 : q11EdgeS000G012082P05LogP5 = N3.frac (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001) (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001) := rfl
  have hBridge3 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hInt4 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge8 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge10 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge9.trans hBridge8
  have hInt11 : (6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60150305141399636382781270836096469667244571679772340778799776461995799009806638367369009403000136293698071712001 : Int) * (35962308888527282822401 : Int) * (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 : Int) = (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401 : Int) * 6047061648795990364884210534536194483744525007669396151822825078862340262134310808088878279482392395598156306354968554656001 * 5705699291685637812051201 := rfl
  have hBridge15 : (q11EdgeS000G012082P05LogP5 * (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401) (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401 : Int) * 34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 = (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401 : Int) * 34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 := rfl
  have hBridge19 : (q11EdgeS000G012082P05LogP5 * (q11EdgeS000G012082P05LogY ^ 2)) = q11EdgeS000G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05LogY ^ 2) 5 q11EdgeS000G012082P05LogP5 q11EdgeS000G012082P05LogP6 q11EdgeS000G012082P05LogP5_exact hBridge19
def q11EdgeS000G012082P05LogPositive : QI := ⟨((937073447475 : Rat) / 1099511627776), ((937073447477 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P05LogPositive_exact : logPos q11EdgeS000G012082P05LogArgument q11EdgeS000G012082P05LogK = q11EdgeS000G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P05LogArgument q11EdgeS000G012082P05LogK q11EdgeS000G012082P05LogDown q11EdgeS000G012082P05LogUp q11EdgeS000G012082P05LogY q11EdgeS000G012082P05LogH0 q11EdgeS000G012082P05LogP6 q11EdgeS000G012082P05LogPositive
    q11EdgeS000G012082P05LogDown_exact q11EdgeS000G012082P05LogUp_exact q11EdgeS000G012082P05LogY_exact q11EdgeS000G012082P05LogH0_exact q11EdgeS000G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05LogDown = N3.frac (1289148936575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P05LogUp = N3.frac (10071476067) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G012082P05LogY = N3.frac (189637308799) (2388660564351) := rfl
  have hBridge7 : q11EdgeS000G012082P05LogH0 = N3.frac (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804) (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795) := rfl
  have hBridge8 : q11EdgeS000G012082P05LogP6 = N3.frac (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401) (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289148936575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289148936574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388660564351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388660564350 rfl
  have hInt15 : (0 : Int) * 2388660564351 ≤ (189637308799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189637308799 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189637308799 : Int) * (777676198778201243401052956104423787785110333372482992033902420929064004484570747748550436293780668417962023537219819013676804 : Int) * (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) = (147476421453334255704611240438526405934166212544043392249708610474758591092476063721754193092069861699953691055782661088239519684531398396 : Int) * 2388660564351 * 776039578262152096826807018598811625413880709317572506150595885120667000307236553704739379200240357435096725982220964514186795 := rfl
  have hBridge21 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0) = N3.frac (147476421453334255704611240438526405934166212544043392249708610474758591092476063721754193092069861699953691055782661088239519684531398396) (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (147476421453334255704611240438526405934166212544043392249708610474758591092476063721754193092069861699953691055782661088239519684531398396 : Int) * (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) = (294952842906668511409222480877052811868332425088086784499417220949517182184952127443508386184139723399907382111565322176479039369062796792 : Int) * 1 * 1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) = N3.frac (294952842906668511409222480877052811868332425088086784499417220949517182184952127443508386184139723399907382111565322176479039369062796792) (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82415275558543112999612842596889222609717919466756917488867459293913470110011192467493927109846801739474776317996081632308858025670745739304352609894084942791551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189637308799 : Int) * (2163143853234184462911701648012275297224470398184886743662052756438624649507179901135532301384879641278742962618883733286923185303334401 : Int) * (82415275558543112999612842596889222609717919466756917488867459293913470110011192467493927109846801739474776317996081632308858025670745739304352609894084942791551 : Int) = (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 2388660564351 * 34502715366314667346781882215630191126658430645610896572853552831896576271359874217878455860575535391311782629507859170798283190780114683276753907201 := rfl
  have hBridge31 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) = N3.frac (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399) (82415275558543112999612842596889222609717919466756917488867459293913470110011192467493927109846801739474776317996081632308858025670745739304352609894084942791551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388660564351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189637308799 : Int) * (189637308799 : Int) * (5705699291685637812051201 : Int) = (35962308888527282822401 : Int) * 2388660564351 * 2388660564351 := rfl
  have hBridge36 : (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) = N3.frac (35962308888527282822401) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G012082P05LogY ^ 2) = (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogY) := pow_two q11EdgeS000G012082P05LogY
  have hBridge38 : (q11EdgeS000G012082P05LogY ^ 2) = N3.frac (35962308888527282822401) (5705699291685637812051201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705699291685637812051201 - (35962308888527282822401 : Int) * 1) * (5705699291685637812051201 : Int) = (5669736982797110529228800 : Int) * 1 * 5705699291685637812051201 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2)) = N3.frac (5669736982797110529228800) (5705699291685637812051201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82415275558543112999612842596889222609717919466756917488867459293913470110011192467493927109846801739474776317996081632308858025670745739304352609894084942791551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705699291685637812051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81895822386328386904682672622315752120220916280670295375957709456788707354742986779326035690473268396535240919566872202452899467191910730504386655952409775308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669736982797110529228800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 5705699291685637812051201 * (81895822386328386904682672622315752120220916280670295375957709456788707354742986779326035690473268396535240919566872202452899467191910730504386655952409775308800 : Int) = (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 82415275558543112999612842596889222609717919466756917488867459293913470110011192467493927109846801739474776317996081632308858025670745739304352609894084942791551 * (5669736982797110529228800 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))) = N3.frac (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399) (81895822386328386904682672622315752120220916280670295375957709456788707354742986779326035690473268396535240919566872202452899467191910730504386655952409775308800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81895822386328386904682672622315752120220916280670295375957709456788707354742986779326035690473268396535240919566872202452899467191910730504386655952409775308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * (40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 : Int) = (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 1 * 81895822386328386904682672622315752120220916280670295375957709456788707354742986779326035690473268396535240919566872202452899467191910730504386655952409775308800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2)))) = N3.frac (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399) (40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G012082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G012082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G012082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((10071476067 : Int) * 1099511627776 - (1289148936575 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289148936575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289148936575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289148936575 : Int) = (1 : Int) * 1099511627776 * (1289148936575 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) / q11EdgeS000G012082P05LogDown) = N3.frac (1) (1289148936575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((294952842906668511409222480877052811868332425088086784499417220949517182184952127443508386184139723399907382111565322176479039369062796792 : Int) * 40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 - (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045) * (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) = (501691512482693868693616207179965402768137586992451819787290682411710225572800581815539305762840580747893135252464691151638889705807814152478454434449573916734157 : Int) * 1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 * 40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) = N3.frac (501691512482693868693616207179965402768137586992451819787290682411710225572800581815539305762840580747893135252464691151638889705807814152478454434449573916734157) (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G012082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((501691512482693868693616207179965402768137586992451819787290682411710225572800581815539305762840580747893135252464691151638889705807814152478454434449573916734157 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) * (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Int) = (51253834922246445657714748876169962905034465948613694038211861038103835792900664453987694779307514090553175563499129943231979864632163875764003696509704606477588693187205625817 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogK : Rat) * L2.lo)) = N3.frac (51253834922246445657714748876169962905034465948613694038211861038103835792900664453987694779307514090553175563499129943231979864632163875764003696509704606477588693187205625817) (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((294952842906668511409222480877052811868332425088086784499417220949517182184952127443508386184139723399907382111565322176479039369062796792 : Int) * 40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 + (410212778872429773856114328094661055082356400519821856502682254670980598149446218079285229788963555882625326436705368278010207359961124286796694399 : Int) * 1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045) * (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) = (501691512482757041461562561365139244374664164794934502672970734977611638640019912827654320480424790673280635640070615451910142332522627724411888447589740607671603 : Int) * 1853695136970384259430118849351605130419059909067504926623043785547270800687425956761619085343819523225764104338964333888840974290531945045 * 40947911193164193452341336311157876060110458140335147687978854728394353677371493389663017845236634198267620459783436101226449733595955365252193327976204887654400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) = N3.frac (501691512482757041461562561365139244374664164794934502672970734977611638640019912827654320480424790673280635640070615451910142332522627724411888447589740607671603) (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289148936575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((501691512482757041461562561365139244374664164794934502672970734977611638640019912827654320480424790673280635640070615451910142332522627724411888447589740607671603 : Int) * 1289148936575 + (1 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) * (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) = (501691512485202832690503476334167506279670232969861046673332104838577481413698473764924048368618121066233817162394369206353892787581980244272914702359367000755507 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 * 1289148936575 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) / q11EdgeS000G012082P05LogDown)) = N3.frac (501691512485202832690503476334167506279670232969861046673332104838577481413698473764924048368618121066233817162394369206353892787581980244272914702359367000755507) (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G012082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((501691512485202832690503476334167506279670232969861046673332104838577481413698473764924048368618121066233817162394369206353892787581980244272914702359367000755507 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800) * (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Int) = (51253834922294300348267274555111226989037207359314842707314909891094426121362736135267279813466891099169522576667710930933045116119466477990049245852750444779166621468115503143 : Int) * 3152989161873642895830282895959156456628505276805806371974371814086365233157604991004052374083220833266606775403324579794436629486888563124418886254167776349388800 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) / q11EdgeS000G012082P05LogDown)) + ((q11EdgeS000G012082P05LogK : Rat) * L2.hi)) = N3.frac (51253834922294300348267274555111226989037207359314842707314909891094426121362736135267279813466891099169522576667710930933045116119466477990049245852750444779166621468115503143) (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937073447475 : Int) * 60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 ≤ (51253834922246445657714748876169962905034465948613694038211861038103835792900664453987694779307514090553175563499129943231979864632163875764003696509704606477588693187205625817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59530584965418086060752931675063135539917965464885286808177242551821070789802510445450941274532438399621203862593313919879252054457692357536099395823512109677099138874439892992 rfl
  have hInt114 : (51253834922246445657714748876169962905034465948613694038211861038103835792900664453987694779307514090553175563499129943231979864632163875764003696509704606477588693187205625817 : Int) * 1099511627776 < ((937073447475 : Int)+1) * 60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607910706305144221654502711364866943993649464424679698291946407040570772804396273834115299015322244654590651172489985501695620997182885162930264480896466322900861125560107007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogK : Rat) * L2.lo))) = N3.frac (937073447475) 1099511627776 := root129_rdn_cert (937073447475 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937073447477 : Int)-1) * 60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 < (51253834922294300348267274555111226989037207359314842707314909891094426121362736135267279813466891099169522576667710930933045116119466477990049245852750444779166621468115503143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52008877999819133859094334585574943182428869174044562537841751251454366188105211192551063258813959687207598636111600766493193548042800176529526832269538647134103743941174099967 rfl
  have hInt118 : (51253834922294300348267274555111226989037207359314842707314909891094426121362736135267279813466891099169522576667710930933045116119466477990049245852750444779166621468115503143 : Int) * 1099511627776 ≤ (937073447477 : Int) * 60138495671723230282407434386428002483911614929309966506469188958861641562606906719285056573547760644275794513765803905380947675454875242699029660304408576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8129617671904096423313099800853059301482745755265403968627437707407275374501695526733993314733800957068195877654203138887754127412075066169502828034869928865896256058825900032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) / q11EdgeS000G012082P05LogDown)) + ((q11EdgeS000G012082P05LogK : Rat) * L2.hi))) = N3.frac (937073447477) 1099511627776 := root129_rup_cert (937073447477 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G012082P05LogPositive.lo = N3.frac (937073447475) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G012082P05LogPositive.hi = N3.frac (937073447477) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937073447475 : Int) * 1099511627776 = (937073447475 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogK : Rat) * L2.lo))) = q11EdgeS000G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937073447477 : Int) * 1099511627776 = (937073447477 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G012082P05LogY * q11EdgeS000G012082P05LogP6) / ((1 : Rat) - (q11EdgeS000G012082P05LogY ^ 2))))) + ((q11EdgeS000G012082P05LogUp - q11EdgeS000G012082P05LogDown) / q11EdgeS000G012082P05LogDown)) + ((q11EdgeS000G012082P05LogK : Rat) * L2.hi))) = q11EdgeS000G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G012082P05LogValue : QI := ⟨((937073447475 : Rat) / 1099511627776), ((937073447477 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P05LogValue_exact : logI q11EdgeS000G012082P05LogArgument = q11EdgeS000G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P05LogArgument q11EdgeS000G012082P05LogK q11EdgeS000G012082P05LogPositive q11EdgeS000G012082P05LogValue q11EdgeS000G012082P05LogK_exact q11EdgeS000G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05LogArgument = N3.frac (916163822931785329093085033022730821376409) (390696818529448854583243992533998506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390696818529448854583243992533998506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390696818529448854583243992533998506249999 rfl
  have hInt7 : (0 : Int) * 390696818529448854583243992533998506250000 < (916163822931785329093085033022730821376409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916163822931785329093085033022730821376408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P05LogPositive.lo = N3.frac (937073447475) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G012082P05LogPositive.hi = N3.frac (937073447477) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P05LogValue.lo = N3.frac (937073447475) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G012082P05LogValue.hi = N3.frac (937073447477) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937073447475 : Int) * 1099511627776 = (937073447475 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G012082P05LogPositive.lo = q11EdgeS000G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937073447477 : Int) * 1099511627776 = (937073447477 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P05LogPositive.hi = q11EdgeS000G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P05AtanMagnitude : Rat := ((957066100022033075653 : Rat) / 13722358412500000000)
def q11EdgeS000G012082P05AtanReduced : Rat := ((13722358412500000000 : Rat) / 957066100022033075653)
def q11EdgeS000G012082P05AtanRatio : Rat := ((13722358412500000000 : Rat) / 957066100022033075653)
def q11EdgeS000G012082P05AtanDown : Rat := ((7882367077 : Rat) / 549755813888)
def q11EdgeS000G012082P05AtanUp : Rat := ((15764734155 : Rat) / 1099511627776)
def q11EdgeS000G012082P05AtanIndex : Nat := 0
theorem q11EdgeS000G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P05AtanArgument = q11EdgeS000G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P05AtanArgument = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt5 : (0 : Int) * 13722358412500000000 ≤ (957066100022033075653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957066100022033075653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P05AtanMagnitude = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hInt8 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957066100022033075653 : Int) * 13722358412500000000 = (957066100022033075653 : Int) * 13722358412500000000 := rfl
  have hBridge11 : q11EdgeS000G012082P05AtanArgument = q11EdgeS000G012082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P05AtanMagnitude = q11EdgeS000G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P05AtanMagnitude = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt5 : (1 : Int) * 13722358412500000000 < (957066100022033075653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943343741609533075652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13722358412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13722358412500000000 * (957066100022033075653 : Int) = (13722358412500000000 : Int) * 1 * (957066100022033075653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P05AtanMagnitude) = N3.frac (13722358412500000000) (957066100022033075653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P05AtanReduced = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hInt14 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13722358412500000000 : Int) * 957066100022033075653 = (13722358412500000000 : Int) * 957066100022033075653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P05AtanMagnitude) = q11EdgeS000G012082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P05AtanIndex_exact : atIdx q11EdgeS000G012082P05AtanReduced = q11EdgeS000G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P05AtanReduced = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (957066100022033075653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957066100022033075652 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13722358412500000000 : Int) * 8 < (1 : Int) * 957066100022033075653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847287232722033075652 rfl
  have hBridge13 : q11EdgeS000G012082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P05AtanIndex]
theorem q11EdgeS000G012082P05AtanRatio_exact : (q11EdgeS000G012082P05AtanReduced - (q11EdgeS000G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P05AtanReduced * ((q11EdgeS000G012082P05AtanIndex : Rat) / 4)) = q11EdgeS000G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P05AtanReduced = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13722358412500000000 : Int) * 1 - (0 : Int) * 957066100022033075653) * (957066100022033075653 : Int) = (13722358412500000000 : Int) * 957066100022033075653 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P05AtanReduced - ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (13722358412500000000) (957066100022033075653) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13722358412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957066100022033075653 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P05AtanReduced * ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P05AtanReduced * ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13722358412500000000 : Int) * 1 * (957066100022033075653 : Int) = (13722358412500000000 : Int) * 957066100022033075653 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P05AtanReduced - ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P05AtanReduced * ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13722358412500000000) (957066100022033075653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P05AtanRatio = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hInt35 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (957066100022033075653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13722358412500000000 : Int) * 957066100022033075653 = (13722358412500000000 : Int) * 957066100022033075653 := rfl
  have hBridge38 : ((q11EdgeS000G012082P05AtanReduced - ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P05AtanReduced * ((q11EdgeS000G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P05AtanDown_exact : rdn q11EdgeS000G012082P05AtanRatio = q11EdgeS000G012082P05AtanDown := by
  have hBridge1 : q11EdgeS000G012082P05AtanRatio = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hInt2 : 0 < (957066100022033075653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15764734154 : Int) * 957066100022033075653 ≤ (13722358412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400637285335485047438 rfl
  have hInt4 : (13722358412500000000 : Int) * 1099511627776 < ((15764734154 : Int)+1) * 957066100022033075653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556428814686548028214 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P05AtanRatio) = N3.frac (15764734154) 1099511627776 := root129_rdn_cert (15764734154 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15764734154 : Int) * 549755813888 = (7882367077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P05AtanRatio) = q11EdgeS000G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P05AtanUp_exact : rup q11EdgeS000G012082P05AtanRatio = q11EdgeS000G012082P05AtanUp := by
  have hBridge1 : q11EdgeS000G012082P05AtanRatio = N3.frac (13722358412500000000) (957066100022033075653) := rfl
  have hInt2 : 0 < (957066100022033075653 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15764734155 : Int)-1) * 957066100022033075653 < (13722358412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400637285335485047437 rfl
  have hInt4 : (13722358412500000000 : Int) * 1099511627776 ≤ (15764734155 : Int) * 957066100022033075653 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556428814686548028215 rfl
  have hBridge5 : (rup q11EdgeS000G012082P05AtanRatio) = N3.frac (15764734155) 1099511627776 := root129_rup_cert (15764734155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P05AtanUp = N3.frac (15764734155) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15764734155 : Int) * 1099511627776 = (15764734155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P05AtanRatio) = q11EdgeS000G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P05AtanH0 : Rat := ((8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G012082P05AtanH1 : Rat := ((9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G012082P05AtanH2 : Rat := ((19128832024258409125740035282975337702876035299525322379866284283103688237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G012082P05AtanH3 : Rat := ((9041595706072448266086597774106315099582133577295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G012082P05AtanH4 : Rat := ((3323986818543601068726623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P05AtanP1 : Rat := ((62131710736573523929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G012082P05AtanP2 : Rat := ((3860349479053245707409933333185135597041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G012082P05AtanP3 : Rat := ((239850117174618556235267390308819283829164474584188715094089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G012082P05AtanP4 : Rat := ((14902298100426665518720680269729527454627820134444905699712199324597727527955681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G012082P05AtanP5 : Rat := ((925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G012082P05AtanP6 : Rat := ((57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G012082P05AtanH6_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 6 0 = q11EdgeS000G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P05AtanH5_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 5 1 = q11EdgeS000G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-62131710736573523929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH6)) = q11EdgeS000G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 5 0 q11EdgeS000G012082P05AtanH6 q11EdgeS000G012082P05AtanH5 q11EdgeS000G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_44d2a66d712698e8 : q11EdgeS000G012082P05AtanH4 = N3.frac (3323986818543601068726623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanH4_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 4 2 = q11EdgeS000G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH4 = N3.frac (3323986818543601068726623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44d2a66d712698e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-62131710736573523929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-62131710736573523929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH5) = N3.frac (-62131710736573523929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-62131710736573523929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323986818543601068726623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH5)) = N3.frac (3323986818543601068726623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323986818543601068726623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323986818543601068726623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH5)) = q11EdgeS000G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 4 1 q11EdgeS000G012082P05AtanH5 q11EdgeS000G012082P05AtanH4 q11EdgeS000G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3a64d933d01044f : q11EdgeS000G012082P05AtanH3 = N3.frac (9041595706072448266086597774106315099582133577295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanH3_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 3 3 = q11EdgeS000G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH3 = N3.frac (9041595706072448266086597774106315099582133577295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3a64d933d01044f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH4 = N3.frac (3323986818543601068726623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_44d2a66d712698e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-62131710736573523929 : Int) * (3323986818543601068726623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-206524987501934328386018332240869219849861767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH4) = N3.frac (-206524987501934328386018332240869219849861767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-206524987501934328386018332240869219849861767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041595706072448266086597774106315099582133577295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH4)) = N3.frac (9041595706072448266086597774106315099582133577295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041595706072448266086597774106315099582133577295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041595706072448266086597774106315099582133577295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH4)) = q11EdgeS000G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 3 2 q11EdgeS000G012082P05AtanH4 q11EdgeS000G012082P05AtanH3 q11EdgeS000G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5776001d60f3a58d : q11EdgeS000G012082P05AtanH2 = N3.frac (19128832024258409125740035282975337702876035299525322379866284283103688237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanH2_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 2 4 = q11EdgeS000G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH2 = N3.frac (19128832024258409125740035282975337702876035299525322379866284283103688237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5776001d60f3a58d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH3 = N3.frac (9041595706072448266086597774106315099582133577295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3a64d933d01044f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-62131710736573523929 : Int) * (9041595706072448266086597774106315099582133577295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-561769809006738605821593451315370263687754266197830208846573053592055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH3) = N3.frac (-561769809006738605821593451315370263687754266197830208846573053592055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-561769809006738605821593451315370263687754266197830208846573053592055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128832024258409125740035282975337702876035299525322379866284283103688237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH3)) = N3.frac (19128832024258409125740035282975337702876035299525322379866284283103688237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128832024258409125740035282975337702876035299525322379866284283103688237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128832024258409125740035282975337702876035299525322379866284283103688237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH3)) = q11EdgeS000G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 2 3 q11EdgeS000G012082P05AtanH3 q11EdgeS000G012082P05AtanH2 q11EdgeS000G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1df26187341d530f : q11EdgeS000G012082P05AtanH1 = N3.frac (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanH1_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 1 5 = q11EdgeS000G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH1 = N3.frac (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1df26187341d530f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH2 = N3.frac (19128832024258409125740035282975337702876035299525322379866284283103688237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5776001d60f3a58d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-62131710736573523929 : Int) * (19128832024258409125740035282975337702876035299525322379866284283103688237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1188507058059727653615756230249341467645099182986087746577925540163234031692686388024075323173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH2) = N3.frac (-1188507058059727653615756230249341467645099182986087746577925540163234031692686388024075323173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1188507058059727653615756230249341467645099182986087746577925540163234031692686388024075323173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH2)) = N3.frac (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH2)) = q11EdgeS000G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 1 4 q11EdgeS000G012082P05AtanH2 q11EdgeS000G012082P05AtanH1 q11EdgeS000G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3adad0ff4164fb2 : q11EdgeS000G012082P05AtanH0 = N3.frac (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanH0_exact : hsum (-q11EdgeS000G012082P05AtanDown ^ 2) 0 6 = q11EdgeS000G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge8 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (-62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P05AtanH0 = N3.frac (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3adad0ff4164fb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P05AtanH1 = N3.frac (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1df26187341d530f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-62131710736573523929 : Int) * (9635784252663233808152048582151909613087525695043318401662926203501492169392681670160886902847707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-598687759906502333434022547779578375622606468810549635479176492046189103382944439672118411964261619903528210207280803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH1) = N3.frac (-598687759906502333434022547779578375622606468810549635479176492046189103382944439672118411964261619903528210207280803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-598687759906502333434022547779578375622606468810549635479176492046189103382944439672118411964261619903528210207280803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH1)) = N3.frac (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P05AtanDown ^ 2)) * q11EdgeS000G012082P05AtanH1)) = q11EdgeS000G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P05AtanDown ^ 2) 0 5 q11EdgeS000G012082P05AtanH1 q11EdgeS000G012082P05AtanH0 q11EdgeS000G012082P05AtanH1_exact hBridge33
theorem q11EdgeS000G012082P05AtanP0_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8a1e45c97ac20b10 : q11EdgeS000G012082P05AtanP1 = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP1_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP1 = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a1e45c97ac20b10
  have hBridge2 : q11EdgeS000G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP0 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62131710736573523929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (62131710736573523929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP0 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 0 q11EdgeS000G012082P05AtanP0 q11EdgeS000G012082P05AtanP1 q11EdgeS000G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_37cf8a27e37a04d9 : q11EdgeS000G012082P05AtanP2 = N3.frac (3860349479053245707409933333185135597041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP2_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP2 = N3.frac (3860349479053245707409933333185135597041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37cf8a27e37a04d9
  have hBridge2 : q11EdgeS000G012082P05AtanP1 = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a1e45c97ac20b10
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62131710736573523929 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3860349479053245707409933333185135597041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP1 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (3860349479053245707409933333185135597041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3860349479053245707409933333185135597041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3860349479053245707409933333185135597041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP1 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 1 q11EdgeS000G012082P05AtanP1 q11EdgeS000G012082P05AtanP2 q11EdgeS000G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df7a1b607f9c83d1 : q11EdgeS000G012082P05AtanP3 = N3.frac (239850117174618556235267390308819283829164474584188715094089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP3_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP3 = N3.frac (239850117174618556235267390308819283829164474584188715094089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df7a1b607f9c83d1
  have hBridge2 : q11EdgeS000G012082P05AtanP2 = N3.frac (3860349479053245707409933333185135597041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37cf8a27e37a04d9
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3860349479053245707409933333185135597041 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (239850117174618556235267390308819283829164474584188715094089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP2 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (239850117174618556235267390308819283829164474584188715094089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239850117174618556235267390308819283829164474584188715094089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (239850117174618556235267390308819283829164474584188715094089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP2 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 2 q11EdgeS000G012082P05AtanP2 q11EdgeS000G012082P05AtanP3 q11EdgeS000G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57e88302b9da7c79 : q11EdgeS000G012082P05AtanP4 = N3.frac (14902298100426665518720680269729527454627820134444905699712199324597727527955681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP4_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP4 = N3.frac (14902298100426665518720680269729527454627820134444905699712199324597727527955681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_57e88302b9da7c79
  have hBridge2 : q11EdgeS000G012082P05AtanP3 = N3.frac (239850117174618556235267390308819283829164474584188715094089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_df7a1b607f9c83d1
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239850117174618556235267390308819283829164474584188715094089 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14902298100426665518720680269729527454627820134444905699712199324597727527955681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP3 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (14902298100426665518720680269729527454627820134444905699712199324597727527955681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14902298100426665518720680269729527454627820134444905699712199324597727527955681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14902298100426665518720680269729527454627820134444905699712199324597727527955681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP3 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 3 q11EdgeS000G012082P05AtanP3 q11EdgeS000G012082P05AtanP4 q11EdgeS000G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7d51c5c2721b64d : q11EdgeS000G012082P05AtanP5 = N3.frac (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP5_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP5 = N3.frac (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7d51c5c2721b64d
  have hBridge2 : q11EdgeS000G012082P05AtanP4 = N3.frac (14902298100426665518720680269729527454627820134444905699712199324597727527955681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_57e88302b9da7c79
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14902298100426665518720680269729527454627820134444905699712199324597727527955681 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP4 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP4 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 4 q11EdgeS000G012082P05AtanP4 q11EdgeS000G012082P05AtanP5 q11EdgeS000G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d928392158bd5887 : q11EdgeS000G012082P05AtanP6 = N3.frac (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanP6_exact : (q11EdgeS000G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P05AtanP6 = N3.frac (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d928392158bd5887
  have hBridge2 : q11EdgeS000G012082P05AtanP5 = N3.frac (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b7d51c5c2721b64d
  have hBridge3 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7882367077 : Int) * (7882367077 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (62131710736573523929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P05AtanDown ^ 2) = (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanDown) := pow_two q11EdgeS000G012082P05AtanDown
  have hBridge10 : (q11EdgeS000G012082P05AtanDown ^ 2) = N3.frac (62131710736573523929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (925905274885898684747864637084642964370754143484659027499528197437214011055761160356195815504990649 : Int) * (62131710736573523929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P05AtanP5 * (q11EdgeS000G012082P05AtanDown ^ 2)) = N3.frac (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P05AtanP5 * (q11EdgeS000G012082P05AtanDown ^ 2)) = q11EdgeS000G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P05AtanDown ^ 2) 5 q11EdgeS000G012082P05AtanP5 q11EdgeS000G012082P05AtanP6 q11EdgeS000G012082P05AtanP5_exact hBridge19
def q11EdgeS000G012082P05AtanSeries : QI := ⟨((20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Rat) / (3465 * 2 ^ 507)), ((20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G012082P05AtanShifted : QI := ⟨((20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Rat) / (3465 * 2 ^ 507)), ((20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS000G012082P05AtanPositive : QI := ⟨((43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Rat) / (66089630126953125 * 2 ^ 507)), ((43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS000G012082P05AtanValue : QI := ⟨((1711345172177 : Rat) / 1099511627776), ((1711345172179 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f0d6876282874fe8 : q11EdgeS000G012082P05AtanSeries.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_635709845f977f2d : q11EdgeS000G012082P05AtanSeries.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanSeries_exact : atser q11EdgeS000G012082P05AtanRatio = q11EdgeS000G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P05AtanRatio q11EdgeS000G012082P05AtanDown q11EdgeS000G012082P05AtanUp q11EdgeS000G012082P05AtanH0 q11EdgeS000G012082P05AtanP6 q11EdgeS000G012082P05AtanSeries
    q11EdgeS000G012082P05AtanDown_exact q11EdgeS000G012082P05AtanUp_exact q11EdgeS000G012082P05AtanH0_exact q11EdgeS000G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05AtanDown = N3.frac (7882367077) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082P05AtanUp = N3.frac (15764734155) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P05AtanH0 = N3.frac (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3adad0ff4164fb2
  have hBridge7 : q11EdgeS000G012082P05AtanP6 = N3.frac (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d928392158bd5887
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7882367077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7882367077 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7882367077 : Int) * (8737190206352533207781565910060068219038860374149606903448734368833485070943838480747555566271314630885374294920232235357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (68869740428040044012566615336963024822125937596796763328236221546211437618378721756650230343805102095999281703101326913172132141489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) = N3.frac (68869740428040044012566615336963024822125937596796763328236221546211437618378721756650230343805102095999281703101326913172132141489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7882367077 : Int) * (57528078708678251317291566365399182711142194239650395679256106736321325914083337091989418713102787231654689020122739921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (453457433616350122369350923528383069765014832940159326892191387589577139478157426928190314496529118591730892964888875652323980917 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) = N3.frac (453457433616350122369350923528383069765014832940159326892191387589577139478157426928190314496529118591730892964888875652323980917) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (453457433616350122369350923528383069765014832940159326892191387589577139478157426928190314496529118591730892964888875652323980917 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34881341047411547874565455656029466905001140995396871299399337506890549190627494379091562653579162968594684074222221204024921609 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat)) = N3.frac (34881341047411547874565455656029466905001140995396871299399337506890549190627494379091562653579162968594684074222221204024921609) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((68869740428040044012566615336963024822125937596796763328236221546211437618378721756650230343805102095999281703101326913172132141489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (34881341047411547874565455656029466905001140995396871299399337506890549190627494379091562653579162968594684074222221204024921609 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) - ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat))) = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((68869740428040044012566615336963024822125937596796763328236221546211437618378721756650230343805102095999281703101326913172132141489 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (34881341047411547874565455656029466905001140995396871299399337506890549190627494379091562653579162968594684074222221204024921609 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (20814601848403768123550860425140493351252756918681443604358197268174043909127899011500848265499247255800885361727121020301744253590830464163841643161909201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) + ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat))) = N3.frac (20814601848403768123550860425140493351252756918681443604358197268174043909127899011500848265499247255800885361727121020301744253590830464163841643161909201) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15764734155 : Int) * 549755813888 - (7882367077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G012082P05AtanUp - q11EdgeS000G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((20814601848403768123550860425140493351252756918681443604358197268174043909127899011500848265499247255800885361727121020301744253590830464163841643161909201 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) + ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P05AtanUp - q11EdgeS000G012082P05AtanDown)) = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P05AtanSeries.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0d6876282874fe8
  have hBridge52 : q11EdgeS000G012082P05AtanSeries.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_635709845f977f2d
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) - ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat))) = q11EdgeS000G012082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanH0) + ((q11EdgeS000G012082P05AtanDown * q11EdgeS000G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P05AtanUp - q11EdgeS000G012082P05AtanDown)) = q11EdgeS000G012082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1068129ba5e666ea : q11EdgeS000G012082P05AtanShifted.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91136f60e71ee51c : q11EdgeS000G012082P05AtanShifted.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanShifted_exact : atanS q11EdgeS000G012082P05AtanReduced = q11EdgeS000G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P05AtanReduced q11EdgeS000G012082P05AtanRatio q11EdgeS000G012082P05AtanIndex q11EdgeS000G012082P05AtanSeries q11EdgeS000G012082P05AtanShifted
    q11EdgeS000G012082P05AtanIndex_exact q11EdgeS000G012082P05AtanRatio_exact q11EdgeS000G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05AtanSeries.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0d6876282874fe8
  have hBridge5 : q11EdgeS000G012082P05AtanSeries.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_635709845f977f2d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P05AtanSeries.lo) = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P05AtanSeries.hi) = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P05AtanShifted.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1068129ba5e666ea
  have hBridge17 : q11EdgeS000G012082P05AtanShifted.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91136f60e71ee51c
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P05AtanSeries.lo) = q11EdgeS000G012082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P05AtanSeries.hi) = q11EdgeS000G012082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_51f8be73b8aefce4 : q11EdgeS000G012082P05AtanPositive.lo = N3.frac (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcd6e49ed14d4528 : q11EdgeS000G012082P05AtanPositive.hi = N3.frac (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P05AtanPositive_exact : atanP q11EdgeS000G012082P05AtanMagnitude = q11EdgeS000G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P05AtanMagnitude q11EdgeS000G012082P05AtanReduced q11EdgeS000G012082P05AtanShifted q11EdgeS000G012082P05AtanPositive
    q11EdgeS000G012082P05AtanReduced_exact q11EdgeS000G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05AtanMagnitude = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt7 : (1 : Int) * 13722358412500000000 < (957066100022033075653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943343741609533075652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P05AtanShifted.lo = N3.frac (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1068129ba5e666ea
  have hBridge24 : q11EdgeS000G012082P05AtanShifted.hi = N3.frac (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91136f60e71ee51c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (20814601849724185448605171104063495597497058829010898263090390265943450508871784884915214461021324971513165596110519496416938827361915331806509356612384721 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P05AtanShifted.hi) = N3.frac (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (20814601848403768123550618697447034789225986180073747320152545610266945808809794174091925513993356207264838257197931716702371892430196104170897750455158831 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P05AtanShifted.lo) = N3.frac (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P05AtanPositive.lo = N3.frac (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51f8be73b8aefce4
  have hBridge46 : q11EdgeS000G012082P05AtanPositive.hi = N3.frac (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcd6e49ed14d4528
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P05AtanShifted.hi) = q11EdgeS000G012082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P05AtanShifted.lo) = q11EdgeS000G012082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P05AtanValue_exact : atanI q11EdgeS000G012082P05AtanArgument = q11EdgeS000G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P05AtanArgument q11EdgeS000G012082P05AtanMagnitude q11EdgeS000G012082P05AtanPositive q11EdgeS000G012082P05AtanValue
    q11EdgeS000G012082P05AtanMagnitude_exact q11EdgeS000G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05AtanArgument = N3.frac (957066100022033075653) (13722358412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13722358412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13722358412499999999 rfl
  have hInt7 : (0 : Int) * 13722358412500000000 ≤ (957066100022033075653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957066100022033075653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P05AtanPositive.lo = N3.frac (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51f8be73b8aefce4
  have hBridge10 : q11EdgeS000G012082P05AtanPositive.hi = N3.frac (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fcd6e49ed14d4528
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1711345172177 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9197719030155257889819763201785247265253650829689253801825083312074057945701514005364542045014135788875656679212970906019391494717175463083807137975617364784712559624192 rfl
  have hInt13 : (43100162782497437784537583306114320875464530705753802250607103648088433340132911259335910833890736778366786053771701530150887696240868469836320446449670244555342303433267 : Int) * 1099511627776 < ((1711345172177 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18493439310567719599427556865372055133258714135006106294755982582586839526325334951350621211600263392100472130606354401712390228748383342897109239214782635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P05AtanPositive.lo) = N3.frac (1711345172177) 1099511627776 := root129_rdn_cert (1711345172177 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1711345172179 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9197719182394080198034084343939542465808701594000758874634890023588821576418091302051786899078700953760056954609803366964337695827615373742992950625659016168480067026943 rfl
  have hInt17 : (43100162782522622746472886487165326143927900497178020138922179904973611051185236272472074073444855412727241892845922432376618081938290429543688377706410458667339170475469 : Int) * 1099511627776 ≤ (1711345172179 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18493439158328897291213235723217759932703663370694601221946175871072075895608757654663376357535698227216071855209521940767444027637943432237923426564740983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS000G012082P05AtanPositive.hi) = N3.frac (1711345172179) 1099511627776 := root129_rup_cert (1711345172179 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P05AtanValue.lo = N3.frac (1711345172177) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G012082P05AtanValue.hi = N3.frac (1711345172179) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711345172177 : Int) * 1099511627776 = (1711345172177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P05AtanPositive.lo) = q11EdgeS000G012082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711345172179 : Int) * 1099511627776 = (1711345172179 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P05AtanPositive.hi) = q11EdgeS000G012082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P05 : EV := ⟨⟨((-928556241947 : Rat) / 1099511627776), ((-928556241945 : Rat) / 1099511627776)⟩, ⟨((937073447475 : Rat) / 2199023255552), ((937073447477 : Rat) / 2199023255552)⟩, ⟨((1711345172177 : Rat) / 1099511627776), ((1711345172179 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G012082P05AtU_exact : edge q11EdgeS000G012082P05U q11EdgeS000G012082Y = q11EdgeS000G012082P05 := by
  refine q11Edge082_exact q11EdgeS000G012082P05U q11EdgeS000G012082Y q11EdgeS000G012082P05LogArgument q11EdgeS000G012082P05AtanArgument q11EdgeS000G012082P05LogValue q11EdgeS000G012082P05AtanValue q11EdgeS000G012082P05
    q11EdgeS000G012082P05LogArgument_exact q11EdgeS000G012082P05AtanArgument_exact q11EdgeS000G012082P05LogValue_exact q11EdgeS000G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P05U = N3.frac (957066100022033075653) (625057452182956422500) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (625057452182956422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625057452182956422499 rfl
  have hInt18 : (0 : Int) * 625057452182956422500 ≤ (957066100022033075653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957066100022033075653 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P05LogValue.lo = N3.frac (937073447475) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G012082P05LogValue.hi = N3.frac (937073447477) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937073447475 : Int) * (2199023255552 : Int) = (937073447475 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) = N3.frac (937073447475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937073447477 : Int) * (2199023255552 : Int) = (937073447477 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) = N3.frac (937073447477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P05AtanValue.lo = N3.frac (1711345172177) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G012082P05AtanValue.hi = N3.frac (1711345172179) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937073447475 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261949808077 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261949808077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957066100022033075653 : Int) * (-1261949808077 : Int) * (1374515873406403401334097182720000 : Int) = (-1207769381239807525291649371449281 : Int) * 625057452182956422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207769381239807525291649371449281) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (1711345172177 : Int) * (4295362104395010629169053696 : Int) = (146773073875714480556328125 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.lo) = N3.frac (146773073875714480556328125) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374515873406403401334097182720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207769381239807525291649371449281 : Int) * 4295362104395010629169053696 + (146773073875714480556328125 : Int) * 1374515873406403401334097182720000) * (1374515873406403401334097182720000 : Int) = (-1160801997599578891513624371449281 : Int) * 1374515873406403401334097182720000 * 4295362104395010629169053696 := rfl
  have hBridge57 : ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.lo)) = N3.frac (-1160801997599578891513624371449281) (1374515873406403401334097182720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937073447477 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261949808075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261949808075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625057452182956422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (54980634936256136053363887308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957066100022033075653 : Int) * (-1261949808075 : Int) * (54980634936256136053363887308800 : Int) = (-48310775249515735723664212211919 : Int) * 625057452182956422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48310775249515735723664212211919) (54980634936256136053363887308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (1711345172179 : Int) * (4295362104395010629169053696 : Int) = (146773073875886010036484375 : Int) * 250022980873182569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.hi) = N3.frac (146773073875886010036484375) (4295362104395010629169053696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (54980634936256136053363887308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295362104395010629169053696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54980634936256136053363887308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48310775249515735723664212211919 : Int) * 4295362104395010629169053696 + (146773073875886010036484375 : Int) * 54980634936256136053363887308800) * (54980634936256136053363887308800 : Int) = (-46432079903904394795197212211919 : Int) * 54980634936256136053363887308800 * 4295362104395010629169053696 := rfl
  have hBridge77 : ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.hi)) = N3.frac (-46432079903904394795197212211919) (54980634936256136053363887308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374515873406403401334097182720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-928556241947 : Int) * 1374515873406403401334097182720000 ≤ (-1160801997599578891513624371449281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402908127992841044939575021010944 rfl
  have hInt80 : (-1160801997599578891513624371449281 : Int) * 1099511627776 < ((-928556241947 : Int)+1) * 1374515873406403401334097182720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 971607745413562356394522161709055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.lo))) = N3.frac (-928556241947) 1099511627776 := root129_rdn_cert (-928556241947 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (54980634936256136053363887308800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-928556241945 : Int)-1) * 54980634936256136053363887308800 < (-46432079903904394795197212211919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47734177447022365024806456262655 rfl
  have hInt84 : (-46432079903904394795197212211919 : Int) * 1099511627776 ≤ (-928556241945 : Int) * 54980634936256136053363887308800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7246457489233771028557431046144 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.hi))) = N3.frac (-928556241945) 1099511627776 := root129_rup_cert (-928556241945 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P05.g.lo = N3.frac (-928556241947) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-928556241947 : Int) * 1099511627776 = (-928556241947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.lo))) = q11EdgeS000G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P05.g.hi = N3.frac (-928556241945) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-928556241945 : Int) * 1099511627776 = (-928556241945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P05AtanValue.hi))) = q11EdgeS000G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P05.l.lo = N3.frac (937073447475) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937073447475 : Int) * 2199023255552 = (937073447475 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.lo) = q11EdgeS000G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P05.l.hi = N3.frac (937073447477) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937073447477 : Int) * 2199023255552 = (937073447477 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P05LogValue.hi) = q11EdgeS000G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P05.a.lo = N3.frac (1711345172177) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711345172177 : Int) * 1099511627776 = (1711345172177 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G012082P05AtanValue.lo = q11EdgeS000G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P05.a.hi = N3.frac (1711345172179) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711345172179 : Int) * 1099511627776 = (1711345172179 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G012082P05AtanValue.hi = q11EdgeS000G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P05_exact : edge (q11EdgeS000G012082X - pinnedEdge 5) q11EdgeS000G012082Y = q11EdgeS000G012082P05 := by
  rw [q11EdgeS000G012082P05U_exact]
  exact q11EdgeS000G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
