/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082P04U : Rat := ((516295217002974533611 : Rat) / 313977208394829445000)
def q11EdgeS002G009082P04LogArgument : Rat := ((268981572519937655366245175024202968699321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082P04AtanArgument : Rat := ((516295217002974533611 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082P04U_exact : q11EdgeS002G009082X - pinnedEdge 4 = q11EdgeS002G009082P04U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (24 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (516295217002974533611 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 4) = N3.frac (516295217002974533611) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P04U = N3.frac (516295217002974533611) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (516295217002974533611 : Int) * 313977208394829445000 = (516295217002974533611 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 4) = q11EdgeS002G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P04LogArgument_exact : q11EdgeS002G009082P04U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P04LogArgument := by
  have hBridge1 : q11EdgeS002G009082P04U = N3.frac (516295217002974533611) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516295217002974533611 : Int) * (516295217002974533611 : Int) * (98581687391410157710469410639008025000000 : Int) = (266560751100148563952338925024202968699321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082P04U * q11EdgeS002G009082P04U) = N3.frac (266560751100148563952338925024202968699321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04U ^ 2) = (q11EdgeS002G009082P04U * q11EdgeS002G009082P04U) := pow_two q11EdgeS002G009082P04U
  have hBridge8 : (q11EdgeS002G009082P04U ^ 2) = N3.frac (266560751100148563952338925024202968699321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((266560751100148563952338925024202968699321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P04U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P04LogArgument = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 = (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P04U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P04AtanArgument_exact : q11EdgeS002G009082P04U / q11EdgeS002G009082Y = q11EdgeS002G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P04U = N3.frac (516295217002974533611) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (516295217002974533611 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (516295217002974533611 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P04U / q11EdgeS002G009082Y) = N3.frac (516295217002974533611) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P04AtanArgument = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516295217002974533611 : Int) * 49201843662500000000 = (516295217002974533611 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P04U / q11EdgeS002G009082Y) = q11EdgeS002G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P04LogK : Int := 2
def q11EdgeS002G009082P04LogDown : Rat := ((750008380027 : Rat) / 1099511627776)
def q11EdgeS002G009082P04LogUp : Rat := ((187502095007 : Rat) / 274877906944)
def q11EdgeS002G009082P04LogY : Rat := ((-349503247749 : Rat) / 1849520007803)
theorem q11EdgeS002G009082P04LogK_exact : logRed q11EdgeS002G009082P04LogArgument = q11EdgeS002G009082P04LogK := by
  have hBridge1 : q11EdgeS002G009082P04LogArgument = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (47389501882094054577646763941752088755081 : Int) * 268981572519937655366245175024202968699321 + (-129302947377759085459171108507330107631868 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P04LogArgument.num = (268981572519937655366245175024202968699321 : Int) ∧ q11EdgeS002G009082P04LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (47389501882094054577646763941752088755081) (-129302947377759085459171108507330107631868) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268981572519937655366245175024202968699321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268981572519937655366245175024202968699321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268981572519937655366245175024202968699321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197163374782820315420938821278016050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268981572519937655366245175024202968699321 : Int) * 1 * (197163374782820315420938821278016050000000 : Int) = (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P04LogArgument / pow2z (1 : Int)) = N3.frac (268981572519937655366245175024202968699321) (197163374782820315420938821278016050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197163374782820315420938821278016050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197163374782820315420938821278016049999999 rfl
  have hInt41 : (4 : Int) * 197163374782820315420938821278016050000000 < (268981572519937655366245175024202968699321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18291218428531704414980239960544706097962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268981572519937655366245175024202968699321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G009082P04LogDown_exact : rdn (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK) = q11EdgeS002G009082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogArgument = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268981572519937655366245175024202968699321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK) = N3.frac (268981572519937655366245175024202968699321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750008380027 : Int) * 394326749565640630841877642556032100000000 ≤ (268981572519937655366245175024202968699321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106186227610149951568035413591143515940096 rfl
  have hInt18 : (268981572519937655366245175024202968699321 : Int) * 1099511627776 < ((750008380027 : Int)+1) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288140521955490679273842228964888584059903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK)) = N3.frac (750008380027) 1099511627776 := root129_rdn_cert (750008380027 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P04LogDown = N3.frac (750008380027) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750008380027 : Int) * 1099511627776 = (750008380027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK)) = q11EdgeS002G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P04LogUp_exact : rup (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK) = q11EdgeS002G009082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogArgument = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394326749565640630841877642556032100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268981572519937655366245175024202968699321 : Int) * 1 * (394326749565640630841877642556032100000000 : Int) = (268981572519937655366245175024202968699321 : Int) * 98581687391410157710469410639008025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK) = N3.frac (268981572519937655366245175024202968699321) (394326749565640630841877642556032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394326749565640630841877642556032100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750008380028 : Int)-1) * 394326749565640630841877642556032100000000 < (268981572519937655366245175024202968699321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106186227610149951568035413591143515940095 rfl
  have hInt18 : (268981572519937655366245175024202968699321 : Int) * 1099511627776 ≤ (750008380028 : Int) * 394326749565640630841877642556032100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288140521955490679273842228964888584059904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK)) = N3.frac (750008380028) 1099511627776 := root129_rup_cert (750008380028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P04LogUp = N3.frac (187502095007) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750008380028 : Int) * 274877906944 = (187502095007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P04LogArgument / pow2z q11EdgeS002G009082P04LogK)) = q11EdgeS002G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P04LogY_exact : logCoordinate q11EdgeS002G009082P04LogDown = q11EdgeS002G009082P04LogY := by
  have hBridge1 : q11EdgeS002G009082P04LogDown = N3.frac (750008380027) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750008380027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349503247749 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P04LogDown - (1 : Rat)) = N3.frac (-349503247749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750008380027 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849520007803 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P04LogDown + (1 : Rat)) = N3.frac (1849520007803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349503247749 : Int) * 1099511627776 * (1849520007803 : Int) = (-349503247749 : Int) * 1099511627776 * (1849520007803 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P04LogDown - (1 : Rat)) / (q11EdgeS002G009082P04LogDown + (1 : Rat))) = N3.frac (-349503247749) (1849520007803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P04LogDown = ((q11EdgeS002G009082P04LogDown - (1 : Rat)) / (q11EdgeS002G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P04LogDown = N3.frac (-349503247749) (1849520007803) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt23 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349503247749 : Int) * 1849520007803 = (-349503247749 : Int) * 1849520007803 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P04LogDown = q11EdgeS002G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P04LogH0 : Rat := ((182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668 : Rat) / 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865)
def q11EdgeS002G009082P04LogH1 : Rat := ((53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409 : Rat) / 158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955)
def q11EdgeS002G009082P04LogH2 : Rat := ((3162948722947632186168970638417314246387877926614619446897242272867741779808 : Rat) / 15410436218265835214378449038473966509521900548884457951016201335646209654665)
def q11EdgeS002G009082P04LogH3 : Rat := ((132394287355858124152242359328048662369921237544775 : Rat) / 901004293259421714515363223246609481829774605591037)
def q11EdgeS002G009082P04LogH4 : Rat := ((38727339533583590851857908 : Rat) / 338651701667097308907794091)
def q11EdgeS002G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P04LogP1 : Rat := ((122152520187098873567001 : Rat) / 3420724259263609180886809)
def q11EdgeS002G009082P04LogP2 : Rat := ((14921238188059597825747110475080625501236134001 : Rat) / 11701354457914567720978743159046876387399670202481)
def q11EdgeS002G009082P04LogP3 : Rat := ((1822666848983460641812400211148010387842773885177363038290470087701001 : Rat) / 40027107060430740816567400099932380544212728698401189483158964508171973129)
def q11EdgeS002G009082P04LogP4 : Rat := ((222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001 : Rat) / 136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361)
def q11EdgeS002G009082P04LogP5 : Rat := ((27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001 : Rat) / 468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049)
def q11EdgeS002G009082P04LogP6 : Rat := ((3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001 : Rat) / 1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641)
theorem q11EdgeS002G009082P04LogH6_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 6 0 = q11EdgeS002G009082P04LogH6 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P04LogH5_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 5 1 = q11EdgeS002G009082P04LogH5 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3420724259263609180886809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH6)) = q11EdgeS002G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 5 0 q11EdgeS002G009082P04LogH6 q11EdgeS002G009082P04LogH5 q11EdgeS002G009082P04LogH6_exact hBridge32
theorem q11EdgeS002G009082P04LogH4_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 4 2 = q11EdgeS002G009082P04LogH4 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH4 = N3.frac (38727339533583590851857908) (338651701667097308907794091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37627966851899700989754899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (1 : Int) * (37627966851899700989754899 : Int) = (122152520187098873567001 : Int) * 3420724259263609180886809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH5) = N3.frac (122152520187098873567001) (37627966851899700989754899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37627966851899700989754899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338651701667097308907794091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37627966851899700989754899 + (122152520187098873567001 : Int) * 9) * (338651701667097308907794091 : Int) = (38727339533583590851857908 : Int) * 9 * 37627966851899700989754899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH5)) = N3.frac (38727339533583590851857908) (338651701667097308907794091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338651701667097308907794091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338651701667097308907794091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38727339533583590851857908 : Int) * 338651701667097308907794091 = (38727339533583590851857908 : Int) * 338651701667097308907794091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH5)) = q11EdgeS002G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 4 1 q11EdgeS002G009082P04LogH5 q11EdgeS002G009082P04LogH4 q11EdgeS002G009082P04LogH5_exact hBridge32
theorem q11EdgeS002G009082P04LogH3_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 3 3 = q11EdgeS002G009082P04LogH3 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH3 = N3.frac (132394287355858124152242359328048662369921237544775) (901004293259421714515363223246609481829774605591037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH4 = N3.frac (38727339533583590851857908) (338651701667097308907794091) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338651701667097308907794091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128714899037060244930766174749515640261396372227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (38727339533583590851857908 : Int) * (128714899037060244930766174749515640261396372227291 : Int) = (525626902685411317353740654076146015503552188212 : Int) * 3420724259263609180886809 * 338651701667097308907794091 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH4) = N3.frac (525626902685411317353740654076146015503552188212) (128714899037060244930766174749515640261396372227291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128714899037060244930766174749515640261396372227291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (901004293259421714515363223246609481829774605591037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128714899037060244930766174749515640261396372227291 + (525626902685411317353740654076146015503552188212 : Int) * 7) * (901004293259421714515363223246609481829774605591037 : Int) = (132394287355858124152242359328048662369921237544775 : Int) * 7 * 128714899037060244930766174749515640261396372227291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH4)) = N3.frac (132394287355858124152242359328048662369921237544775) (901004293259421714515363223246609481829774605591037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (901004293259421714515363223246609481829774605591037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (901004293259421714515363223246609481829774605591037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132394287355858124152242359328048662369921237544775 : Int) * 901004293259421714515363223246609481829774605591037 = (132394287355858124152242359328048662369921237544775 : Int) * 901004293259421714515363223246609481829774605591037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH4)) = q11EdgeS002G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 3 2 q11EdgeS002G009082P04LogH4 q11EdgeS002G009082P04LogH3 q11EdgeS002G009082P04LogH4_exact hBridge32
theorem q11EdgeS002G009082P04LogH2_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 2 4 = q11EdgeS002G009082P04LogH2 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH2 = N3.frac (3162948722947632186168970638417314246387877926614619446897242272867741779808) (15410436218265835214378449038473966509521900548884457951016201335646209654665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH3 = N3.frac (132394287355858124152242359328048662369921237544775) (901004293259421714515363223246609481829774605591037) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (901004293259421714515363223246609481829774605591037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3082087243653167042875689807694793301904380109776891590203240267129241930933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (132394287355858124152242359328048662369921237544775 : Int) * (3082087243653167042875689807694793301904380109776891590203240267129241930933 : Int) = (16172295858893028658656166144504188896699563367545571338800401147699969775 : Int) * 3420724259263609180886809 * 901004293259421714515363223246609481829774605591037 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH3) = N3.frac (16172295858893028658656166144504188896699563367545571338800401147699969775) (3082087243653167042875689807694793301904380109776891590203240267129241930933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3082087243653167042875689807694793301904380109776891590203240267129241930933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15410436218265835214378449038473966509521900548884457951016201335646209654665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3082087243653167042875689807694793301904380109776891590203240267129241930933 + (16172295858893028658656166144504188896699563367545571338800401147699969775 : Int) * 5) * (15410436218265835214378449038473966509521900548884457951016201335646209654665 : Int) = (3162948722947632186168970638417314246387877926614619446897242272867741779808 : Int) * 5 * 3082087243653167042875689807694793301904380109776891590203240267129241930933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH3)) = N3.frac (3162948722947632186168970638417314246387877926614619446897242272867741779808) (15410436218265835214378449038473966509521900548884457951016201335646209654665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15410436218265835214378449038473966509521900548884457951016201335646209654665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15410436218265835214378449038473966509521900548884457951016201335646209654665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3162948722947632186168970638417314246387877926614619446897242272867741779808 : Int) * 15410436218265835214378449038473966509521900548884457951016201335646209654665 = (3162948722947632186168970638417314246387877926614619446897242272867741779808 : Int) * 15410436218265835214378449038473966509521900548884457951016201335646209654665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH3)) = q11EdgeS002G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 2 3 q11EdgeS002G009082P04LogH3 q11EdgeS002G009082P04LogH2 q11EdgeS002G009082P04LogH3_exact hBridge32
theorem q11EdgeS002G009082P04LogH1_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 1 5 = q11EdgeS002G009082P04LogH1 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH1 = N3.frac (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409) (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH2 = N3.frac (3162948722947632186168970638417314246387877926614619446897242272867741779808) (15410436218265835214378449038473966509521900548884457951016201335646209654665) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15410436218265835214378449038473966509521900548884457951016201335646209654665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (3162948722947632186168970638417314246387877926614619446897242272867741779808 : Int) * (52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985 : Int) = (386362157730619242787335218199454738036142706327622710226849500788095502184528547175373413276915808 : Int) * 3420724259263609180886809 * 15410436218265835214378449038473966509521900548884457951016201335646209654665 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH2) = N3.frac (386362157730619242787335218199454738036142706327622710226849500788095502184528547175373413276915808) (52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985 + (386362157730619242787335218199454738036142706327622710226849500788095502184528547175373413276915808 : Int) * 3) * (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 : Int) = (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409 : Int) * 3 * 52714853017656493897326297607864655800406768475637070863182142589940729078999906605672403362343813985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH2)) = N3.frac (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409) (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409 : Int) * 158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 = (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409 : Int) * 158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH2)) = q11EdgeS002G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 1 4 q11EdgeS002G009082P04LogH2 q11EdgeS002G009082P04LogH1 q11EdgeS002G009082P04LogH2_exact hBridge32
theorem q11EdgeS002G009082P04LogH0_exact : hsum (q11EdgeS002G009082P04LogY ^ 2) 0 6 = q11EdgeS002G009082P04LogH0 := by
  have hBridge1 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt2 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge6 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge8 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P04LogH0 = N3.frac (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668) (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P04LogH1 = N3.frac (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409) (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955) := rfl
  have hInt19 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122152520187098873567001 : Int) * (53873939490848351625688303262463020014515196594619938993862691092305015585553492247198523602174561409 : Int) * (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) = (2193612493738132160759473648786194970463138576446758575274517228111057903997060591042764073658198995629557183283256850154803 : Int) * 3420724259263609180886809 * 158144559052969481691978892823593967401220305426911212589546427769822187236999719817017210087031441955 := rfl
  have hBridge23 : ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH1) = N3.frac (2193612493738132160759473648786194970463138576446758575274517228111057903997060591042764073658198995629557183283256850154803) (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 + (2193612493738132160759473648786194970463138576446758575274517228111057903997060591042764073658198995629557183283256850154803 : Int) * 1) * (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) = (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668 : Int) * 1 * 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH1)) = N3.frac (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668) (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668 : Int) * 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 = (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668 : Int) * 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P04LogY ^ 2) * q11EdgeS002G009082P04LogH1)) = q11EdgeS002G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 0 5 q11EdgeS002G009082P04LogH1 q11EdgeS002G009082P04LogH0 q11EdgeS002G009082P04LogH1_exact hBridge32
theorem q11EdgeS002G009082P04LogP0_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P04LogP0 := by
  have hBridge1 : q11EdgeS002G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P04LogP1_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P04LogP1 := by
  have hBridge1 : q11EdgeS002G009082P04LogP1 = N3.frac (122152520187098873567001) (3420724259263609180886809) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122152520187098873567001 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP0 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122152520187098873567001 : Int) * 3420724259263609180886809 = (122152520187098873567001 : Int) * 3420724259263609180886809 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP0 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 0 q11EdgeS002G009082P04LogP0 q11EdgeS002G009082P04LogP1 q11EdgeS002G009082P04LogP0_exact hBridge19
theorem q11EdgeS002G009082P04LogP2_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P04LogP2 := by
  have hBridge1 : q11EdgeS002G009082P04LogP2 = N3.frac (14921238188059597825747110475080625501236134001) (11701354457914567720978743159046876387399670202481) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP1 = N3.frac (122152520187098873567001) (3420724259263609180886809) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11701354457914567720978743159046876387399670202481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122152520187098873567001 : Int) * (122152520187098873567001 : Int) * (11701354457914567720978743159046876387399670202481 : Int) = (14921238188059597825747110475080625501236134001 : Int) * 3420724259263609180886809 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP1 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (14921238188059597825747110475080625501236134001) (11701354457914567720978743159046876387399670202481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11701354457914567720978743159046876387399670202481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11701354457914567720978743159046876387399670202481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14921238188059597825747110475080625501236134001 : Int) * 11701354457914567720978743159046876387399670202481 = (14921238188059597825747110475080625501236134001 : Int) * 11701354457914567720978743159046876387399670202481 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP1 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 1 q11EdgeS002G009082P04LogP1 q11EdgeS002G009082P04LogP2 q11EdgeS002G009082P04LogP1_exact hBridge19
theorem q11EdgeS002G009082P04LogP3_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P04LogP3 := by
  have hBridge1 : q11EdgeS002G009082P04LogP3 = N3.frac (1822666848983460641812400211148010387842773885177363038290470087701001) (40027107060430740816567400099932380544212728698401189483158964508171973129) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP2 = N3.frac (14921238188059597825747110475080625501236134001) (11701354457914567720978743159046876387399670202481) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (11701354457914567720978743159046876387399670202481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40027107060430740816567400099932380544212728698401189483158964508171973129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14921238188059597825747110475080625501236134001 : Int) * (122152520187098873567001 : Int) * (40027107060430740816567400099932380544212728698401189483158964508171973129 : Int) = (1822666848983460641812400211148010387842773885177363038290470087701001 : Int) * 11701354457914567720978743159046876387399670202481 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP2 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (1822666848983460641812400211148010387842773885177363038290470087701001) (40027107060430740816567400099932380544212728698401189483158964508171973129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40027107060430740816567400099932380544212728698401189483158964508171973129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40027107060430740816567400099932380544212728698401189483158964508171973129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1822666848983460641812400211148010387842773885177363038290470087701001 : Int) * 40027107060430740816567400099932380544212728698401189483158964508171973129 = (1822666848983460641812400211148010387842773885177363038290470087701001 : Int) * 40027107060430740816567400099932380544212728698401189483158964508171973129 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP2 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 2 q11EdgeS002G009082P04LogP2 q11EdgeS002G009082P04LogP3 q11EdgeS002G009082P04LogP2_exact hBridge19
theorem q11EdgeS002G009082P04LogP4_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P04LogP4 := by
  have hBridge1 : q11EdgeS002G009082P04LogP4 = N3.frac (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001) (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP3 = N3.frac (1822666848983460641812400211148010387842773885177363038290470087701001) (40027107060430740816567400099932380544212728698401189483158964508171973129) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (40027107060430740816567400099932380544212728698401189483158964508171973129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1822666848983460641812400211148010387842773885177363038290470087701001 : Int) * (122152520187098873567001 : Int) * (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 : Int) = (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001 : Int) * 40027107060430740816567400099932380544212728698401189483158964508171973129 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP3 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001) (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001 : Int) * 136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 = (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001 : Int) * 136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP3 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 3 q11EdgeS002G009082P04LogP3 q11EdgeS002G009082P04LogP4 q11EdgeS002G009082P04LogP3_exact hBridge19
theorem q11EdgeS002G009082P04LogP5_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P04LogP5 := by
  have hBridge1 : q11EdgeS002G009082P04LogP5 = N3.frac (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001) (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP4 = N3.frac (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001) (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222643349064808070050922660803689486160199705743414475109794078442751098795323278268428268001 : Int) * (122152520187098873567001 : Int) * (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 : Int) = (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001 : Int) * 136921696149757127006042331448999105975082515521135248995278292441404491114285471703045203538555361 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP4 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001) (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001 : Int) * 468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 = (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001 : Int) * 468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP4 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 4 q11EdgeS002G009082P04LogP4 q11EdgeS002G009082P04LogP5 q11EdgeS002G009082P04LogP4_exact hBridge19
theorem q11EdgeS002G009082P04LogP6_exact : (q11EdgeS002G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P04LogP6 := by
  have hBridge1 : q11EdgeS002G009082P04LogP6 = N3.frac (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001) (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641) := rfl
  have hBridge2 : q11EdgeS002G009082P04LogP5 = N3.frac (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001) (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049) := rfl
  have hBridge3 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hInt4 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge8 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge10 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge9.trans hBridge8
  have hInt11 : (468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27196446191162268890266926773203819005448294460691756280982492184010496591058380530384708178292927045806159257835001 : Int) * (122152520187098873567001 : Int) * (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 : Int) = (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001 : Int) * 468371367638994917475383068658598505159936870426671423977674517573932242354718837698488326760050299670439990002636721133049 * 3420724259263609180886809 := rfl
  have hBridge15 : (q11EdgeS002G009082P04LogP5 * (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001) (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001 : Int) * 1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 = (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001 : Int) * 1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 := rfl
  have hBridge19 : (q11EdgeS002G009082P04LogP5 * (q11EdgeS002G009082P04LogY ^ 2)) = q11EdgeS002G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04LogY ^ 2) 5 q11EdgeS002G009082P04LogP5 q11EdgeS002G009082P04LogP6 q11EdgeS002G009082P04LogP5_exact hBridge19
def q11EdgeS002G009082P04LogPositive : QI := ⟨((1103642883019 : Rat) / 1099511627776), ((137955360601 : Rat) / 137438953472)⟩
theorem q11EdgeS002G009082P04LogPositive_exact : logPos q11EdgeS002G009082P04LogArgument q11EdgeS002G009082P04LogK = q11EdgeS002G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P04LogArgument q11EdgeS002G009082P04LogK q11EdgeS002G009082P04LogDown q11EdgeS002G009082P04LogUp q11EdgeS002G009082P04LogY q11EdgeS002G009082P04LogH0 q11EdgeS002G009082P04LogP6 q11EdgeS002G009082P04LogPositive
    q11EdgeS002G009082P04LogDown_exact q11EdgeS002G009082P04LogUp_exact q11EdgeS002G009082P04LogY_exact q11EdgeS002G009082P04LogH0_exact q11EdgeS002G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04LogDown = N3.frac (750008380027) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P04LogUp = N3.frac (187502095007) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082P04LogY = N3.frac (-349503247749) (1849520007803) := rfl
  have hBridge7 : q11EdgeS002G009082P04LogH0 = N3.frac (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668) (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865) := rfl
  have hBridge8 : q11EdgeS002G009082P04LogP6 = N3.frac (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001) (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750008380027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750008380026 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849520007803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849520007802 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349503247749 : Int) * 1 < (0 : Int) * 1849520007803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349503247748 rfl
  have hBridge16 : q11EdgeS002G009082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P04LogY) = N3.frac (349503247749) (1849520007803) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349503247749) (1849520007803))
  have hInt18 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349503247749 : Int) * (182516589034751175388781955082346619457038833690715256806679206494074971210563813104960769876277564368748953334298394486378668 : Int) * (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) = (-63790140635715056822474411042485980236386067353320062440718961305265414363585726817597236894994413657461160230381731387265739207832618332 : Int) * 1849520007803 * 180322976541013043228022481433560424486575695114268498231404689265963913306566752513918005802619365373119396151015137636223865 := rfl
  have hBridge22 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0) = N3.frac (-63790140635715056822474411042485980236386067353320062440718961305265414363585726817597236894994413657461160230381731387265739207832618332) (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63790140635715056822474411042485980236386067353320062440718961305265414363585726817597236894994413657461160230381731387265739207832618332 : Int) * (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) = (-127580281271430113644948822084971960472772134706640124881437922610530828727171453635194473789988827314922320460763462774531478415665236664 : Int) * 1 * 333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) = N3.frac (-127580281271430113644948822084971960472772134706640124881437922610530828727171453635194473789988827314922320460763462774531478415665236664) (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2963244175548197249595370883459002708874207450180086631418885653983304415260685548909833114998364169754703392981170439741576084165910101002160088983570409151723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349503247749 : Int) * (3322114442383297321255723834329415256629601780624234306223598304226367988482217232088929125509904312522527420807694817851103212405576402001 : Int) * (2963244175548197249595370883459002708874207450180086631418885653983304415260685548909833114998364169754703392981170439741576084165910101002160088983570409151723 : Int) = (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 1849520007803 * 1602169299627184461159895828662753340228136563205554429649825057001665024155831440277412726823020384940241429826369308148285161925710985821098050641 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) = N3.frac (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749) (2963244175548197249595370883459002708874207450180086631418885653983304415260685548909833114998364169754703392981170439741576084165910101002160088983570409151723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849520007803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349503247749 : Int) * (-349503247749 : Int) * (3420724259263609180886809 : Int) = (122152520187098873567001 : Int) * 1849520007803 * 1849520007803 := rfl
  have hBridge37 : (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) = N3.frac (122152520187098873567001) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P04LogY ^ 2) = (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogY) := pow_two q11EdgeS002G009082P04LogY
  have hBridge39 : (q11EdgeS002G009082P04LogY ^ 2) = N3.frac (122152520187098873567001) (3420724259263609180886809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3420724259263609180886809 - (122152520187098873567001 : Int) * 1) * (3420724259263609180886809 : Int) = (3298571739076510307319808 : Int) * 1 * 3420724259263609180886809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2)) = N3.frac (3298571739076510307319808) (3420724259263609180886809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2963244175548197249595370883459002708874207450180086631418885653983304415260685548909833114998364169754703392981170439741576084165910101002160088983570409151723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420724259263609180886809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2857428062778302041262447630025200747767730150466033740702007597725545551395868725801121285897042506529982989893382476758270034359251271772586241800297173221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3298571739076510307319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 3420724259263609180886809 * (2857428062778302041262447630025200747767730150466033740702007597725545551395868725801121285897042506529982989893382476758270034359251271772586241800297173221376 : Int) = (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 2963244175548197249595370883459002708874207450180086631418885653983304415260685548909833114998364169754703392981170439741576084165910101002160088983570409151723 * (3298571739076510307319808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))) = N3.frac (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749) (2857428062778302041262447630025200747767730150466033740702007597725545551395868725801121285897042506529982989893382476758270034359251271772586241800297173221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2857428062778302041262447630025200747767730150466033740702007597725545551395868725801121285897042506529982989893382476758270034359251271772586241800297173221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * (1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 : Int) = (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 1 * 2857428062778302041262447630025200747767730150466033740702007597725545551395868725801121285897042506529982989893382476758270034359251271772586241800297173221376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2)))) = N3.frac (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749) (1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G009082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G009082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187502095007 : Int) * 1099511627776 - (750008380027 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750008380027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750008380027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750008380027 : Int) = (1 : Int) * 1099511627776 * (750008380027 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) / q11EdgeS002G009082P04LogDown) = N3.frac (1) (750008380027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127580281271430113644948822084971960472772134706640124881437922610530828727171453635194473789988827314922320460763462774531478415665236664 : Int) * 1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 - (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595) * (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) = (-210416355579705351753031475404641912348016083013473981196212754059286400397306533800778240605570206319625047228964731343498197309954138848947448012389538030633621 : Int) * 333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 * 1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) = N3.frac (-210416355579705351753031475404641912348016083013473981196212754059286400397306533800778240605570206319625047228964731343498197309954138848947448012389538030633621) (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210416355579705351753031475404641912348016083013473981196212754059286400397306533800778240605570206319625047228964731343498197309954138848947448012389538030633621 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) * (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Int) = (52654424046214917907218974928415167508059916789672151037255095219627800240301097694502073161687497656928836767527049516883334564379781718903030858301481716226027861799662105467 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogK : Rat) * L2.lo)) = N3.frac (52654424046214917907218974928415167508059916789672151037255095219627800240301097694502073161687497656928836767527049516883334564379781718903030858301481716226027861799662105467) (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127580281271430113644948822084971960472772134706640124881437922610530828727171453635194473789988827314922320460763462774531478415665236664 : Int) * 1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 + (1161089787006820549690367291053957851716116125860723310601491410712284564856943147747614028953190002892844424298197739608997553838355939497703522345749 : Int) * 333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595) * (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) = (-210416354685666215757779652143059098236468537192064564283455804896138014148847418860932016839907404025668745001474524633885937811026022393413374599157825824406891 : Int) * 333510952979194629660616916169258098922483471896492021825584692590836367281077755640681999958162767922730693575676165527319881770254818595 * 1428714031389151020631223815012600373883865075233016870351003798862772775697934362900560642948521253264991494946691238379135017179625635886293120900148586610688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) = N3.frac (-210416354685666215757779652143059098236468537192064564283455804896138014148847418860932016839907404025668745001474524633885937811026022393413374599157825824406891) (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750008380027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210416354685666215757779652143059098236468537192064564283455804896138014148847418860932016839907404025668745001474524633885937811026022393413374599157825824406891 : Int) * 750008380027 + (1 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) * (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) = (-210416354684932817416197093575219773444593292578711502215797069110734722259820420739071064059051181962587179583760365947717399477828443392205653111054433737817451 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 * 750008380027 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) / q11EdgeS002G009082P04LogDown)) = N3.frac (-210416354684932817416197093575219773444593292578711502215797069110734722259820420739071064059051181962587179583760365947717399477828443392205653111054433737817451) (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210416354684932817416197093575219773444593292578711502215797069110734722259820420739071064059051181962587179583760365947717399477828443392205653111054433737817451 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880) * (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Int) = (52654424131547076409600728052041093067037886223678096363898682432808447244205095686715466524095795559653226734517971182150786926748808638295972224932361693685803376697305615493 : Int) * 550054902084823142943021168779851143945288053964711495085136462562167518643704729716715847535180682507021725554476126775966981614155869816222851546557205845114880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) / q11EdgeS002G009082P04LogDown)) + ((q11EdgeS002G009082P04LogK : Rat) * L2.hi)) = N3.frac (52654424131547076409600728052041093067037886223678096363898682432808447244205095686715466524095795559653226734517971182150786926748808638295972224932361693685803376697305615493) (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103642883019 : Int) * 52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 ≤ (52654424046214917907218974928415167508059916789672151037255095219627800240301097694502073161687497656928836767527049516883334564379781718903030858301481716226027861799662105467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5960416848924154354667341984410166034564398745052205023803394818417865946591446940092614565974928742515983329141964915275811326744519409730666183080165994075250388804558651392 rfl
  have hInt115 : (52654424046214917907218974928415167508059916789672151037255095219627800240301097694502073161687497656928836767527049516883334564379781718903030858301481716226027861799662105467 : Int) * 1099511627776 < ((1103642883019 : Int)+1) * 52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46496906424240894525244192208614578375501066606501854489778497439479274426991844086663276045214024896230442829236266779514740966475606724781553393427135893924749611195441348607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogK : Rat) * L2.lo))) = N3.frac (1103642883019) 1099511627776 := root129_rdn_cert (1103642883019 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103642884808 : Int)-1) * 52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 < (52654424131547076409600728052041093067037886223678096363898682432808447244205095686715466524095795559653226734517971182150786926748808638295972224932361693685803376697305615493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35966901023216506991358179522637024144562704725944394095452747301673137232451000150701716314146740366697200941584843970673706796054694690726916352108356198731804124053994733567 rfl
  have hInt119 : (52654424131547076409600728052041093067037886223678096363898682432808447244205095686715466524095795559653226734517971182150786926748808638295972224932361693685803376697305615493 : Int) * 1099511627776 ≤ (1103642884808 : Int) * 52457323273165048879911534193024744410065465351554059513581892257897140373583291026755890611188953638746426158378231694790552293220126134512219576507301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16490422249948541888553354670387720265502760625609665418129144956224003141132290876054174297042213272049225216793387724116845497165431443785303224398945689268195875946005266432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) / q11EdgeS002G009082P04LogDown)) + ((q11EdgeS002G009082P04LogK : Rat) * L2.hi))) = N3.frac (1103642884808) 1099511627776 := root129_rup_cert (1103642884808 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P04LogPositive.lo = N3.frac (1103642883019) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082P04LogPositive.hi = N3.frac (137955360601) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103642883019 : Int) * 1099511627776 = (1103642883019 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogK : Rat) * L2.lo))) = q11EdgeS002G009082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103642884808 : Int) * 137438953472 = (137955360601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P04LogY * q11EdgeS002G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P04LogY) * q11EdgeS002G009082P04LogP6) / ((1 : Rat) - (q11EdgeS002G009082P04LogY ^ 2))))) + ((q11EdgeS002G009082P04LogUp - q11EdgeS002G009082P04LogDown) / q11EdgeS002G009082P04LogDown)) + ((q11EdgeS002G009082P04LogK : Rat) * L2.hi))) = q11EdgeS002G009082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P04LogValue : QI := ⟨((1103642883019 : Rat) / 1099511627776), ((137955360601 : Rat) / 137438953472)⟩
theorem q11EdgeS002G009082P04LogValue_exact : logI q11EdgeS002G009082P04LogArgument = q11EdgeS002G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P04LogArgument q11EdgeS002G009082P04LogK q11EdgeS002G009082P04LogPositive q11EdgeS002G009082P04LogValue q11EdgeS002G009082P04LogK_exact q11EdgeS002G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04LogArgument = N3.frac (268981572519937655366245175024202968699321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (268981572519937655366245175024202968699321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268981572519937655366245175024202968699320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P04LogPositive.lo = N3.frac (1103642883019) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082P04LogPositive.hi = N3.frac (137955360601) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G009082P04LogValue.lo = N3.frac (1103642883019) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082P04LogValue.hi = N3.frac (137955360601) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1103642883019 : Int) * 1099511627776 = (1103642883019 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082P04LogPositive.lo = q11EdgeS002G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137955360601 : Int) * 137438953472 = (137955360601 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G009082P04LogPositive.hi = q11EdgeS002G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P04AtanMagnitude : Rat := ((516295217002974533611 : Rat) / 49201843662500000000)
def q11EdgeS002G009082P04AtanReduced : Rat := ((49201843662500000000 : Rat) / 516295217002974533611)
def q11EdgeS002G009082P04AtanRatio : Rat := ((49201843662500000000 : Rat) / 516295217002974533611)
def q11EdgeS002G009082P04AtanDown : Rat := ((26195283935 : Rat) / 274877906944)
def q11EdgeS002G009082P04AtanUp : Rat := ((104781135741 : Rat) / 1099511627776)
def q11EdgeS002G009082P04AtanIndex : Nat := 0
theorem q11EdgeS002G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P04AtanArgument = q11EdgeS002G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P04AtanArgument = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (516295217002974533611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516295217002974533611 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P04AtanMagnitude = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516295217002974533611 : Int) * 49201843662500000000 = (516295217002974533611 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082P04AtanArgument = q11EdgeS002G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P04AtanMagnitude = q11EdgeS002G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P04AtanMagnitude = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (516295217002974533611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467093373340474533610 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (516295217002974533611 : Int) = (49201843662500000000 : Int) * 1 * (516295217002974533611 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P04AtanMagnitude) = N3.frac (49201843662500000000) (516295217002974533611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P04AtanReduced = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hInt14 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 516295217002974533611 = (49201843662500000000 : Int) * 516295217002974533611 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P04AtanMagnitude) = q11EdgeS002G009082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P04AtanIndex_exact : atIdx q11EdgeS002G009082P04AtanReduced = q11EdgeS002G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P04AtanReduced = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (516295217002974533611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516295217002974533610 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 516295217002974533611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122680467702974533610 rfl
  have hBridge13 : q11EdgeS002G009082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P04AtanIndex]
theorem q11EdgeS002G009082P04AtanRatio_exact : (q11EdgeS002G009082P04AtanReduced - (q11EdgeS002G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P04AtanReduced * ((q11EdgeS002G009082P04AtanIndex : Rat) / 4)) = q11EdgeS002G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P04AtanReduced = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 516295217002974533611) * (516295217002974533611 : Int) = (49201843662500000000 : Int) * 516295217002974533611 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P04AtanReduced - ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (516295217002974533611) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 516295217002974533611 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P04AtanReduced * ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P04AtanReduced * ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (516295217002974533611 : Int) = (49201843662500000000 : Int) * 516295217002974533611 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P04AtanReduced - ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P04AtanReduced * ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (516295217002974533611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P04AtanRatio = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hInt35 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (516295217002974533611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 516295217002974533611 = (49201843662500000000 : Int) * 516295217002974533611 := rfl
  have hBridge38 : ((q11EdgeS002G009082P04AtanReduced - ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P04AtanReduced * ((q11EdgeS002G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P04AtanDown_exact : rdn q11EdgeS002G009082P04AtanRatio = q11EdgeS002G009082P04AtanDown := by
  have hBridge1 : q11EdgeS002G009082P04AtanRatio = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hInt2 : 0 < (516295217002974533611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104781135740 : Int) * 516295217002974533611 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234213979542616642860 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((104781135740 : Int)+1) * 516295217002974533611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282081237460357890750 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P04AtanRatio) = N3.frac (104781135740) 1099511627776 := root129_rdn_cert (104781135740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104781135740 : Int) * 274877906944 = (26195283935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P04AtanRatio) = q11EdgeS002G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P04AtanUp_exact : rup q11EdgeS002G009082P04AtanRatio = q11EdgeS002G009082P04AtanUp := by
  have hBridge1 : q11EdgeS002G009082P04AtanRatio = N3.frac (49201843662500000000) (516295217002974533611) := rfl
  have hInt2 : 0 < (516295217002974533611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104781135741 : Int)-1) * 516295217002974533611 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234213979542616642859 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (104781135741 : Int) * 516295217002974533611 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282081237460357890751 rfl
  have hBridge5 : (rup q11EdgeS002G009082P04AtanRatio) = N3.frac (104781135741) 1099511627776 := root129_rup_cert (104781135741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P04AtanUp = N3.frac (104781135741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104781135741 : Int) * 1099511627776 = (104781135741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P04AtanRatio) = q11EdgeS002G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P04AtanH0 : Rat := ((1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G009082P04AtanH1 : Rat := ((7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G009082P04AtanH2 : Rat := ((297006336978264256850657020198604484301805054655236758545529473578688133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G009082P04AtanH3 : Rat := ((561227510771566499546632650713063994014454073279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G009082P04AtanH4 : Rat := ((824960764881140135852471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P04AtanP1 : Rat := ((686192900435269084225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G009082P04AtanP2 : Rat := ((470860696607767110558853180682070143850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G009082P04AtanP3 : Rat := ((323101267106254980329008438961480041933990667953575558943890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G009082P04AtanP4 : Rat := ((221709795609951705736681975912603870695866892919223794100678133607412280502312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G009082P04AtanP5 : Rat := ((152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G009082P04AtanP6 : Rat := ((104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G009082P04AtanH6_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 6 0 = q11EdgeS002G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P04AtanH5_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 5 1 = q11EdgeS002G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-686192900435269084225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH6)) = q11EdgeS002G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 5 0 q11EdgeS002G009082P04AtanH6 q11EdgeS002G009082P04AtanH5 q11EdgeS002G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_99e764f086587acc : q11EdgeS002G009082P04AtanH4 = N3.frac (824960764881140135852471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanH4_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 4 2 = q11EdgeS002G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH4 = N3.frac (824960764881140135852471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_99e764f086587acc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-686192900435269084225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-686192900435269084225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH5) = N3.frac (-686192900435269084225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-686192900435269084225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824960764881140135852471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH5)) = N3.frac (824960764881140135852471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824960764881140135852471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824960764881140135852471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH5)) = q11EdgeS002G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 4 1 q11EdgeS002G009082P04AtanH5 q11EdgeS002G009082P04AtanH4 q11EdgeS002G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebb8d3764346df68 : q11EdgeS002G009082P04AtanH3 = N3.frac (561227510771566499546632650713063994014454073279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanH3_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 3 3 = q11EdgeS002G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH3 = N3.frac (561227510771566499546632650713063994014454073279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebb8d3764346df68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH4 = N3.frac (824960764881140135852471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_99e764f086587acc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-686192900435269084225 : Int) * (824960764881140135852471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-566082219999087621778370455562297141873369975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH4) = N3.frac (-566082219999087621778370455562297141873369975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-566082219999087621778370455562297141873369975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561227510771566499546632650713063994014454073279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH4)) = N3.frac (561227510771566499546632650713063994014454073279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561227510771566499546632650713063994014454073279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561227510771566499546632650713063994014454073279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH4)) = q11EdgeS002G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 3 2 q11EdgeS002G009082P04AtanH4 q11EdgeS002G009082P04AtanH3 q11EdgeS002G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e555eff149b580a : q11EdgeS002G009082P04AtanH2 = N3.frac (297006336978264256850657020198604484301805054655236758545529473578688133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanH2_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 2 4 = q11EdgeS002G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH2 = N3.frac (297006336978264256850657020198604484301805054655236758545529473578688133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e555eff149b580a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH3 = N3.frac (561227510771566499546632650713063994014454073279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebb8d3764346df68
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-686192900435269084225 : Int) * (561227510771566499546632650713063994014454073279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-385110333420407438522168617253836121496720540378621824989471372923775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH3) = N3.frac (-385110333420407438522168617253836121496720540378621824989471372923775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-385110333420407438522168617253836121496720540378621824989471372923775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297006336978264256850657020198604484301805054655236758545529473578688133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH3)) = N3.frac (297006336978264256850657020198604484301805054655236758545529473578688133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297006336978264256850657020198604484301805054655236758545529473578688133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297006336978264256850657020198604484301805054655236758545529473578688133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH3)) = q11EdgeS002G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 2 3 q11EdgeS002G009082P04AtanH3 q11EdgeS002G009082P04AtanH2 q11EdgeS002G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcda9089294f45a6 : q11EdgeS002G009082P04AtanH1 = N3.frac (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanH1_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 1 5 = q11EdgeS002G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH1 = N3.frac (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fcda9089294f45a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH2 = N3.frac (297006336978264256850657020198604484301805054655236758545529473578688133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e555eff149b580a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-686192900435269084225 : Int) * (297006336978264256850657020198604484301805054655236758545529473578688133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-40760727963754012736049608880974930161494797438712097237443525700620689022239523425557000385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH2) = N3.frac (-40760727963754012736049608880974930161494797438712097237443525700620689022239523425557000385) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-40760727963754012736049608880974930161494797438712097237443525700620689022239523425557000385 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH2)) = N3.frac (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH2)) = q11EdgeS002G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 1 4 q11EdgeS002G009082P04AtanH2 q11EdgeS002G009082P04AtanH1 q11EdgeS002G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3dedd6f63c030f5 : q11EdgeS002G009082P04AtanH0 = N3.frac (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanH0_exact : hsum (-q11EdgeS002G009082P04AtanDown ^ 2) 0 6 = q11EdgeS002G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge8 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (-686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P04AtanH0 = N3.frac (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3dedd6f63c030f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P04AtanH1 = N3.frac (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fcda9089294f45a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-686192900435269084225 : Int) * (7488124240568506562112125655480086753084732385550588285113731575113172594903052942628279701311 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-5138297691455350147280027073364729637179741675103621431356022484619942873769028553673451627248231662076795501918975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH1) = N3.frac (-5138297691455350147280027073364729637179741675103621431356022484619942873769028553673451627248231662076795501918975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-5138297691455350147280027073364729637179741675103621431356022484619942873769028553673451627248231662076795501918975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH1)) = N3.frac (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P04AtanDown ^ 2)) * q11EdgeS002G009082P04AtanH1)) = q11EdgeS002G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P04AtanDown ^ 2) 0 5 q11EdgeS002G009082P04AtanH1 q11EdgeS002G009082P04AtanH0 q11EdgeS002G009082P04AtanH1_exact hBridge33
theorem q11EdgeS002G009082P04AtanP0_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bd5f09a5b9c7c5ba : q11EdgeS002G009082P04AtanP1 = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP1_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP1 = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bd5f09a5b9c7c5ba
  have hBridge2 : q11EdgeS002G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP0 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686192900435269084225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (686192900435269084225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP0 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 0 q11EdgeS002G009082P04AtanP0 q11EdgeS002G009082P04AtanP1 q11EdgeS002G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77cf7cbef811b7f7 : q11EdgeS002G009082P04AtanP2 = N3.frac (470860696607767110558853180682070143850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP2_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP2 = N3.frac (470860696607767110558853180682070143850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_77cf7cbef811b7f7
  have hBridge2 : q11EdgeS002G009082P04AtanP1 = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bd5f09a5b9c7c5ba
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (686192900435269084225 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (470860696607767110558853180682070143850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP1 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (470860696607767110558853180682070143850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470860696607767110558853180682070143850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (470860696607767110558853180682070143850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP1 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 1 q11EdgeS002G009082P04AtanP1 q11EdgeS002G009082P04AtanP2 q11EdgeS002G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fd15bf51c6d7e17 : q11EdgeS002G009082P04AtanP3 = N3.frac (323101267106254980329008438961480041933990667953575558943890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP3_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP3 = N3.frac (323101267106254980329008438961480041933990667953575558943890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8fd15bf51c6d7e17
  have hBridge2 : q11EdgeS002G009082P04AtanP2 = N3.frac (470860696607767110558853180682070143850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_77cf7cbef811b7f7
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470860696607767110558853180682070143850625 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (323101267106254980329008438961480041933990667953575558943890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP2 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (323101267106254980329008438961480041933990667953575558943890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323101267106254980329008438961480041933990667953575558943890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (323101267106254980329008438961480041933990667953575558943890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP2 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 2 q11EdgeS002G009082P04AtanP2 q11EdgeS002G009082P04AtanP3 q11EdgeS002G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f3ffda6dbdd7c89b : q11EdgeS002G009082P04AtanP4 = N3.frac (221709795609951705736681975912603870695866892919223794100678133607412280502312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP4_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP4 = N3.frac (221709795609951705736681975912603870695866892919223794100678133607412280502312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f3ffda6dbdd7c89b
  have hBridge2 : q11EdgeS002G009082P04AtanP3 = N3.frac (323101267106254980329008438961480041933990667953575558943890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8fd15bf51c6d7e17
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323101267106254980329008438961480041933990667953575558943890625 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (221709795609951705736681975912603870695866892919223794100678133607412280502312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP3 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (221709795609951705736681975912603870695866892919223794100678133607412280502312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221709795609951705736681975912603870695866892919223794100678133607412280502312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (221709795609951705736681975912603870695866892919223794100678133607412280502312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP3 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 3 q11EdgeS002G009082P04AtanP3 q11EdgeS002G009082P04AtanP4 q11EdgeS002G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7bdc09ed108ce9d : q11EdgeS002G009082P04AtanP5 = N3.frac (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP5_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP5 = N3.frac (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b7bdc09ed108ce9d
  have hBridge2 : q11EdgeS002G009082P04AtanP4 = N3.frac (221709795609951705736681975912603870695866892919223794100678133607412280502312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f3ffda6dbdd7c89b
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221709795609951705736681975912603870695866892919223794100678133607412280502312890625 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP4 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP4 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 4 q11EdgeS002G009082P04AtanP4 q11EdgeS002G009082P04AtanP5 q11EdgeS002G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cfcbcad97558ccd7 : q11EdgeS002G009082P04AtanP6 = N3.frac (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanP6_exact : (q11EdgeS002G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P04AtanP6 = N3.frac (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cfcbcad97558ccd7
  have hBridge2 : q11EdgeS002G009082P04AtanP5 = N3.frac (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b7bdc09ed108ce9d
  have hBridge3 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26195283935 : Int) * (26195283935 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686192900435269084225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P04AtanDown ^ 2) = (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanDown) := pow_two q11EdgeS002G009082P04AtanDown
  have hBridge10 : (q11EdgeS002G009082P04AtanDown ^ 2) = N3.frac (686192900435269084225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152135687704503449518256045681682039229564516699211936996393898222689822920276078131612117396756337890625 : Int) * (686192900435269084225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P04AtanP5 * (q11EdgeS002G009082P04AtanDown ^ 2)) = N3.frac (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P04AtanP5 * (q11EdgeS002G009082P04AtanDown ^ 2)) = q11EdgeS002G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P04AtanDown ^ 2) 5 q11EdgeS002G009082P04AtanP5 q11EdgeS002G009082P04AtanP6 q11EdgeS002G009082P04AtanP5_exact hBridge19
def q11EdgeS002G009082P04AtanSeries : QI := ⟨((43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Rat) / (9009 * 2 ^ 494)), ((43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G009082P04AtanShifted : QI := ⟨((43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Rat) / (9009 * 2 ^ 494)), ((43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G009082P04AtanPositive : QI := ⟨((64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Rat) / (859165191650390625 * 2 ^ 494)), ((64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G009082P04AtanValue : QI := ⟨((811321584835 : Rat) / 549755813888), ((202830396209 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9e730763b003239b : q11EdgeS002G009082P04AtanSeries.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26d7eb1ed6f36ab0 : q11EdgeS002G009082P04AtanSeries.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanSeries_exact : atser q11EdgeS002G009082P04AtanRatio = q11EdgeS002G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P04AtanRatio q11EdgeS002G009082P04AtanDown q11EdgeS002G009082P04AtanUp q11EdgeS002G009082P04AtanH0 q11EdgeS002G009082P04AtanP6 q11EdgeS002G009082P04AtanSeries
    q11EdgeS002G009082P04AtanDown_exact q11EdgeS002G009082P04AtanUp_exact q11EdgeS002G009082P04AtanH0_exact q11EdgeS002G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04AtanDown = N3.frac (26195283935) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G009082P04AtanUp = N3.frac (104781135741) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P04AtanH0 = N3.frac (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c3dedd6f63c030f5
  have hBridge7 : q11EdgeS002G009082P04AtanP6 = N3.frac (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cfcbcad97558ccd7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (26195283935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26195283935 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (26195283935 : Int) * (1701461095689880530734555897264105543295336465476931037374154435586772881354203906053206955537454677030360279328244993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (44570256505952625208820185844961934390428774274527533716430072270735183957431438624949821417620545792004010132349288656877087455 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) = N3.frac (44570256505952625208820185844961934390428774274527533716430072270735183957431438624949821417620545792004010132349288656877087455) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26195283935 : Int) * (104394428805667526550015527809010701799784148524013738491393518159341144596918765192493484224142037452747173741617011962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) = N3.frac (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat)) = N3.frac (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((44570256505952625208820185844961934390428774274527533716430072270735183957431438624949821417620545792004010132349288656877087455 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) - ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat))) = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((44570256505952625208820185844961934390428774274527533716430072270735183957431438624949821417620545792004010132349288656877087455 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2734641703796603795186807729615923785098961292298751045622891762002519855244178180346961749888843852844116361930433954394211605224609375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (43779233774977486676706974546997493110036878443250185718179250001089589260830000974059108536460779025728256927644227263557138408032409733402808257302315 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) + ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat))) = N3.frac (43779233774977486676706974546997493110036878443250185718179250001089589260830000974059108536460779025728256927644227263557138408032409733402808257302315) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104781135741 : Int) * 274877906944 - (26195283935 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G009082P04AtanUp - q11EdgeS002G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((43779233774977486676706974546997493110036878443250185718179250001089589260830000974059108536460779025728256927644227263557138408032409733402808257302315 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) + ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P04AtanUp - q11EdgeS002G009082P04AtanDown)) = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P04AtanSeries.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e730763b003239b
  have hBridge52 : q11EdgeS002G009082P04AtanSeries.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26d7eb1ed6f36ab0
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) - ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat))) = q11EdgeS002G009082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanH0) + ((q11EdgeS002G009082P04AtanDown * q11EdgeS002G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P04AtanUp - q11EdgeS002G009082P04AtanDown)) = q11EdgeS002G009082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14abc342ff0204b6 : q11EdgeS002G009082P04AtanShifted.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_709fe6a42246acd0 : q11EdgeS002G009082P04AtanShifted.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanShifted_exact : atanS q11EdgeS002G009082P04AtanReduced = q11EdgeS002G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P04AtanReduced q11EdgeS002G009082P04AtanRatio q11EdgeS002G009082P04AtanIndex q11EdgeS002G009082P04AtanSeries q11EdgeS002G009082P04AtanShifted
    q11EdgeS002G009082P04AtanIndex_exact q11EdgeS002G009082P04AtanRatio_exact q11EdgeS002G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04AtanSeries.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e730763b003239b
  have hBridge5 : q11EdgeS002G009082P04AtanSeries.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26d7eb1ed6f36ab0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P04AtanSeries.lo) = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P04AtanSeries.hi) = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P04AtanShifted.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14abc342ff0204b6
  have hBridge17 : q11EdgeS002G009082P04AtanShifted.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_709fe6a42246acd0
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P04AtanSeries.lo) = q11EdgeS002G009082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P04AtanSeries.hi) = q11EdgeS002G009082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a92bc944e9e06d76 : q11EdgeS002G009082P04AtanPositive.lo = N3.frac (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8db0a86d0c609b91 : q11EdgeS002G009082P04AtanPositive.hi = N3.frac (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P04AtanPositive_exact : atanP q11EdgeS002G009082P04AtanMagnitude = q11EdgeS002G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P04AtanMagnitude q11EdgeS002G009082P04AtanReduced q11EdgeS002G009082P04AtanShifted q11EdgeS002G009082P04AtanPositive
    q11EdgeS002G009082P04AtanReduced_exact q11EdgeS002G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04AtanMagnitude = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (516295217002974533611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467093373340474533610 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P04AtanShifted.lo = N3.frac (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14abc342ff0204b6
  have hBridge24 : q11EdgeS002G009082P04AtanShifted.hi = N3.frac (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_709fe6a42246acd0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (43779233775396564441006438385522860033893712545649670839358901099014449753912777252242379057500500956984595869220989475214792935840615379871428381200171 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P04AtanShifted.hi) = N3.frac (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (43779233774973696463305512454137364194523630772884038557828123932140355932847865481539740105502818136742910990064185318279502826571619356117966948708565 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P04AtanShifted.lo) = N3.frac (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P04AtanPositive.lo = N3.frac (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a92bc944e9e06d76
  have hBridge46 : q11EdgeS002G009082P04AtanPositive.hi = N3.frac (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8db0a86d0c609b91
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P04AtanShifted.hi) = q11EdgeS002G009082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P04AtanShifted.lo) = q11EdgeS002G009082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P04AtanValue_exact : atanI q11EdgeS002G009082P04AtanArgument = q11EdgeS002G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P04AtanArgument q11EdgeS002G009082P04AtanMagnitude q11EdgeS002G009082P04AtanPositive q11EdgeS002G009082P04AtanValue
    q11EdgeS002G009082P04AtanMagnitude_exact q11EdgeS002G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04AtanArgument = N3.frac (516295217002974533611) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (516295217002974533611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516295217002974533611 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P04AtanPositive.lo = N3.frac (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a92bc944e9e06d76
  have hBridge10 : q11EdgeS002G009082P04AtanPositive.hi = N3.frac (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8db0a86d0c609b91
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622643169670 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41397213651521996947719458526453907615375902967658616833664782127218238665233614652971505366196258409645531942973816306958343217913720828489997167771384978296052645888 rfl
  have hInt13 : (64851157360219379865708239673163494276537996567699721726859502469015582686839976252725272827922914388368039602585975620756613735892869243774467896760134315918341039813 : Int) * 1099511627776 < ((1622643169670 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2546274926285462446838056228556459960388348074948766132101069512258283201996492334003241012708427790633969342139859108143361177234260675141828137828615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P04AtanPositive.lo) = N3.frac (1622643169670) 1099511627776 := root129_rdn_cert (1622643169670 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622643169672 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41794646573869031777715426837900608953234150973816067076549654619260939378611286132854154507082239698409804184237011074345421947379634288995650465066226466087675887615 rfl
  have hInt17 : (64851157360259707698884359506664704257166530770499816316196565870422514352365456184855936282137994330445713177234558286084878356315801285835009590627239846910621260091 : Int) * 1099511627776 ≤ (1622643169672 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2148842003938427616842087917109758622530100068791315889216197020215582488618820854120591871822446501869697100876664340756282447768347214636174840533773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G009082P04AtanPositive.hi) = N3.frac (1622643169672) 1099511627776 := root129_rup_cert (1622643169672 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P04AtanValue.lo = N3.frac (811321584835) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G009082P04AtanValue.hi = N3.frac (202830396209) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622643169670 : Int) * 549755813888 = (811321584835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P04AtanPositive.lo) = q11EdgeS002G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622643169672 : Int) * 137438953472 = (202830396209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P04AtanPositive.hi) = q11EdgeS002G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P04 : EV := ⟨⟨((-161582419511 : Rat) / 274877906944), ((-161582419143 : Rat) / 274877906944)⟩, ⟨((1103642883019 : Rat) / 2199023255552), ((137955360601 : Rat) / 274877906944)⟩, ⟨((811321584835 : Rat) / 549755813888), ((202830396209 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G009082P04AtU_exact : edge q11EdgeS002G009082P04U q11EdgeS002G009082Y = q11EdgeS002G009082P04 := by
  refine q11Edge082_exact q11EdgeS002G009082P04U q11EdgeS002G009082Y q11EdgeS002G009082P04LogArgument q11EdgeS002G009082P04AtanArgument q11EdgeS002G009082P04LogValue q11EdgeS002G009082P04AtanValue q11EdgeS002G009082P04
    q11EdgeS002G009082P04LogArgument_exact q11EdgeS002G009082P04AtanArgument_exact q11EdgeS002G009082P04LogValue_exact q11EdgeS002G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P04U = N3.frac (516295217002974533611) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (516295217002974533611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516295217002974533611 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P04LogValue.lo = N3.frac (1103642883019) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082P04LogValue.hi = N3.frac (137955360601) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1103642883019 : Int) * (2199023255552 : Int) = (1103642883019 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) = N3.frac (1103642883019) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137955360601 : Int) * (274877906944 : Int) = (137955360601 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) = N3.frac (137955360601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P04AtanValue.lo = N3.frac (811321584835) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G009082P04AtanValue.hi = N3.frac (202830396209) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1103642883019 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095380372533 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1095380372533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (516295217002974533611 : Int) * (-1095380372533 : Int) * (690443182973526590347689328640000 : Int) = (-565539647137724320395929109706663 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-565539647137724320395929109706663) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (811321584835 : Int) * (1078817473396135297418264576 : Int) = (249490736106646255363671875 : Int) * 62795441678965889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.lo) = N3.frac (249490736106646255363671875) (1078817473396135297418264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-565539647137724320395929109706663 : Int) * 1078817473396135297418264576 + (249490736106646255363671875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-405865576029470716963179109706663 : Int) * 690443182973526590347689328640000 * 1078817473396135297418264576 := rfl
  have hBridge57 : ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.lo)) = N3.frac (-405865576029470716963179109706663) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137955360601 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136922546343 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136922546343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (516295217002974533611 : Int) * (-136922546343 : Int) * (86305397871690823793461166080000 : Int) = (-70692455776759022147200958634573 : Int) * 313977208394829445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-70692455776759022147200958634573) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269704368349033824354566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (202830396209 : Int) * (269704368349033824354566144 : Int) = (62372684026738441721640625 : Int) * 62795441678965889 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.hi) = N3.frac (62372684026738441721640625) (269704368349033824354566144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269704368349033824354566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-70692455776759022147200958634573 : Int) * 269704368349033824354566144 + (62372684026738441721640625 : Int) * 86305397871690823793461166080000) * (86305397871690823793461166080000 : Int) = (-50733196888202720796275958634573 : Int) * 86305397871690823793461166080000 * 269704368349033824354566144 := rfl
  have hBridge77 : ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.hi)) = N3.frac (-50733196888202720796275958634573) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-646329678044 : Int) * 690443182973526590347689328640000 ≤ (-405865576029470716963179109706663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546788758784283429814191377088512 rfl
  have hInt80 : (-405865576029470716963179109706663 : Int) * 1099511627776 < ((-646329678044 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143654424189243160533497951551487 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.lo))) = N3.frac (-646329678044) 1099511627776 := root129_rdn_cert (-646329678044 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86305397871690823793461166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-646329676572 : Int)-1) * 86305397871690823793461166080000 < (-50733196888202720796275958634573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85941261294262267527636663140351 rfl
  have hInt84 : (-50733196888202720796275958634573 : Int) * 1099511627776 ≤ (-646329676572 : Int) * 86305397871690823793461166080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364136577428556265824502939648 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.hi))) = N3.frac (-646329676572) 1099511627776 := root129_rup_cert (-646329676572 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P04.g.lo = N3.frac (-161582419511) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-646329678044 : Int) * 274877906944 = (-161582419511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.lo))) = q11EdgeS002G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P04.g.hi = N3.frac (-161582419143) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-646329676572 : Int) * 274877906944 = (-161582419143 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P04AtanValue.hi))) = q11EdgeS002G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P04.l.lo = N3.frac (1103642883019) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103642883019 : Int) * 2199023255552 = (1103642883019 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.lo) = q11EdgeS002G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P04.l.hi = N3.frac (137955360601) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137955360601 : Int) * 274877906944 = (137955360601 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P04LogValue.hi) = q11EdgeS002G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P04.a.lo = N3.frac (811321584835) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (811321584835 : Int) * 549755813888 = (811321584835 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G009082P04AtanValue.lo = q11EdgeS002G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P04.a.hi = N3.frac (202830396209) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (202830396209 : Int) * 137438953472 = (202830396209 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G009082P04AtanValue.hi = q11EdgeS002G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P04_exact : edge (q11EdgeS002G009082X - pinnedEdge 4) q11EdgeS002G009082Y = q11EdgeS002G009082P04 := by
  rw [q11EdgeS002G009082P04U_exact]
  exact q11EdgeS002G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
