/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G026.Coordinates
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
def q11EdgeS004G026082P07U : Rat := ((639029432042467911707 : Rat) / 751917791685643105625)
def q11EdgeS004G026082P07LogArgument : Rat := ((824339609628194746374543306872753547653849 : Rat) / 565380365453414180261965817041094906640625)
def q11EdgeS004G026082P07AtanArgument : Rat := ((639029432042467911707 : Rat) / 644965886393750000000)
theorem q11EdgeS004G026082P07U_exact : q11EdgeS004G026082X - pinnedEdge 7 = q11EdgeS004G026082P07U := by
  have hBridge1 : q11EdgeS004G026082X = N3.frac (11879495581510531244281) (6015342333485144845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6015342333485144845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11879495581510531244281 : Int) * 32 - (36 : Int) * 6015342333485144845000) * (751917791685643105625 : Int) = (639029432042467911707 : Int) * 6015342333485144845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G026082X - pinnedEdge 7) = N3.frac (639029432042467911707) (751917791685643105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G026082P07U = N3.frac (639029432042467911707) (751917791685643105625) := rfl
  have hInt9 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (639029432042467911707 : Int) * 751917791685643105625 = (639029432042467911707 : Int) * 751917791685643105625 := rfl
  have hBridge12 : (q11EdgeS004G026082X - pinnedEdge 7) = q11EdgeS004G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G026082P07LogArgument_exact : q11EdgeS004G026082P07U ^ 2 + q11EdgeS004G026082Y ^ 2 = q11EdgeS004G026082P07LogArgument := by
  have hBridge1 : q11EdgeS004G026082P07U = N3.frac (639029432042467911707) (751917791685643105625) := rfl
  have hInt2 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (639029432042467911707 : Int) * (639029432042467911707 : Int) * (565380365453414180261965817041094906640625 : Int) = (408358615016519114994504244372753547653849 : Int) * 751917791685643105625 * 751917791685643105625 := rfl
  have hBridge6 : (q11EdgeS004G026082P07U * q11EdgeS004G026082P07U) = N3.frac (408358615016519114994504244372753547653849) (565380365453414180261965817041094906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07U ^ 2) = (q11EdgeS004G026082P07U * q11EdgeS004G026082P07U) := pow_two q11EdgeS004G026082P07U
  have hBridge8 : (q11EdgeS004G026082P07U ^ 2) = N3.frac (408358615016519114994504244372753547653849) (565380365453414180261965817041094906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt10 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031945418230000000 : Int) * (1031945418230000000 : Int) * (1447373735560740301470632491625202961 : Int) = (1064911346205889616332900000000000000 : Int) * 1203068466697028969 * 1203068466697028969 := rfl
  have hBridge14 : (q11EdgeS004G026082Y * q11EdgeS004G026082Y) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G026082Y ^ 2) = (q11EdgeS004G026082Y * q11EdgeS004G026082Y) := pow_two q11EdgeS004G026082Y
  have hBridge16 : (q11EdgeS004G026082Y ^ 2) = N3.frac (1064911346205889616332900000000000000) (1447373735560740301470632491625202961) := hBridge15.trans hBridge14
  have hInt17 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447373735560740301470632491625202961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((408358615016519114994504244372753547653849 : Int) * 1447373735560740301470632491625202961 + (1064911346205889616332900000000000000 : Int) * 565380365453414180261965817041094906640625) * (565380365453414180261965817041094906640625 : Int) = (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 * 1447373735560740301470632491625202961 := rfl
  have hBridge21 : ((q11EdgeS004G026082P07U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G026082P07LogArgument = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := rfl
  have hInt23 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 = (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 := rfl
  have hBridge26 : ((q11EdgeS004G026082P07U ^ 2) + (q11EdgeS004G026082Y ^ 2)) = q11EdgeS004G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G026082P07AtanArgument_exact : q11EdgeS004G026082P07U / q11EdgeS004G026082Y = q11EdgeS004G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G026082P07U = N3.frac (639029432042467911707) (751917791685643105625) := rfl
  have hBridge2 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
  have hInt3 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1031945418230000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (639029432042467911707 : Int) * 1203068466697028969 * (644965886393750000000 : Int) = (639029432042467911707 : Int) * 751917791685643105625 * (1031945418230000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G026082P07U / q11EdgeS004G026082Y) = N3.frac (639029432042467911707) (644965886393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G026082P07AtanArgument = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hInt10 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (639029432042467911707 : Int) * 644965886393750000000 = (639029432042467911707 : Int) * 644965886393750000000 := rfl
  have hBridge13 : (q11EdgeS004G026082P07U / q11EdgeS004G026082Y) = q11EdgeS004G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G026082P07LogK : Int := 1
def q11EdgeS004G026082P07LogDown : Rat := ((100194824737 : Rat) / 137438953472)
def q11EdgeS004G026082P07LogUp : Rat := ((801558597897 : Rat) / 1099511627776)
def q11EdgeS004G026082P07LogY : Rat := ((-37244128735 : Rat) / 237633778209)
theorem q11EdgeS004G026082P07LogK_exact : logRed q11EdgeS004G026082P07LogArgument = q11EdgeS004G026082P07LogK := by
  have hBridge1 : q11EdgeS004G026082P07LogArgument = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := rfl
  have hInt2 : (565380365453414180261965817041094906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (99666233333981946462850489461818654179899 : Int) * 824339609628194746374543306872753547653849 + (-145316018913672222658310634651092896496162 : Int) * 565380365453414180261965817041094906640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G026082P07LogArgument.num = (824339609628194746374543306872753547653849 : Int) ∧ q11EdgeS004G026082P07LogArgument.den = (565380365453414180261965817041094906640625 : Nat) := N3.canonical hInt2 (99666233333981946462850489461818654179899) (-145316018913672222658310634651092896496162) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 824339609628194746374543306872753547653849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (824339609628194746374543306872753547653849 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 824339609628194746374543306872753547653849 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 565380365453414180261965817041094906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (565380365453414180261965817041094906640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 565380365453414180261965817041094906640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1130760730906828360523931634082189813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (824339609628194746374543306872753547653849 : Int) * 1 * (1130760730906828360523931634082189813281250 : Int) = (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G026082P07LogArgument / pow2z (1 : Int)) = N3.frac (824339609628194746374543306872753547653849) (1130760730906828360523931634082189813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1130760730906828360523931634082189813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130760730906828360523931634082189813281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (824339609628194746374543306872753547653849 : Int) * 3 ≤ (4 : Int) * 1130760730906828360523931634082189813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2050024094742729202972096615710498610163453 rfl
  have hBridge42 : (q11EdgeS004G026082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1130760730906828360523931634082189813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130760730906828360523931634082189813281249 rfl
  have hInt45 : (2 : Int) * 1130760730906828360523931634082189813281250 ≤ (824339609628194746374543306872753547653849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211497367070927518075766652453881016399047 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G026082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G026082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 824339609628194746374543306872753547653849 : Int) - (Nat.log2 565380365453414180261965817041094906640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G026082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G026082P07LogDown_exact : rdn (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK) = q11EdgeS004G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogArgument = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := rfl
  have hInt10 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1130760730906828360523931634082189813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824339609628194746374543306872753547653849 : Int) * 1 * (1130760730906828360523931634082189813281250 : Int) = (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK) = N3.frac (824339609628194746374543306872753547653849) (1130760730906828360523931634082189813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1130760730906828360523931634082189813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (801558597896 : Int) * 1130760730906828360523931634082189813281250 ≤ (824339609628194746374543306872753547653849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 995314456714549339986947725109510675459824 rfl
  have hInt18 : (824339609628194746374543306872753547653849 : Int) * 1099511627776 < ((801558597896 : Int)+1) * 1130760730906828360523931634082189813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135446274192279020536983908972679137821425 rfl
  have hBridge19 : (rdn (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK)) = N3.frac (801558597896) 1099511627776 := root129_rdn_cert (801558597896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P07LogDown = N3.frac (100194824737) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (801558597896 : Int) * 137438953472 = (100194824737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK)) = q11EdgeS004G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P07LogUp_exact : rup (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK) = q11EdgeS004G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogArgument = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := rfl
  have hInt10 : (565380365453414180261965817041094906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1130760730906828360523931634082189813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824339609628194746374543306872753547653849 : Int) * 1 * (1130760730906828360523931634082189813281250 : Int) = (824339609628194746374543306872753547653849 : Int) * 565380365453414180261965817041094906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK) = N3.frac (824339609628194746374543306872753547653849) (1130760730906828360523931634082189813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1130760730906828360523931634082189813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((801558597897 : Int)-1) * 1130760730906828360523931634082189813281250 < (824339609628194746374543306872753547653849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995314456714549339986947725109510675459823 rfl
  have hInt18 : (824339609628194746374543306872753547653849 : Int) * 1099511627776 ≤ (801558597897 : Int) * 1130760730906828360523931634082189813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135446274192279020536983908972679137821426 rfl
  have hBridge19 : (rup (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK)) = N3.frac (801558597897) 1099511627776 := root129_rup_cert (801558597897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G026082P07LogUp = N3.frac (801558597897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (801558597897 : Int) * 1099511627776 = (801558597897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G026082P07LogArgument / pow2z q11EdgeS004G026082P07LogK)) = q11EdgeS004G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G026082P07LogY_exact : logCoordinate q11EdgeS004G026082P07LogDown = q11EdgeS004G026082P07LogY := by
  have hBridge1 : q11EdgeS004G026082P07LogDown = N3.frac (100194824737) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((100194824737 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37244128735 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G026082P07LogDown - (1 : Rat)) = N3.frac (-37244128735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((100194824737 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (237633778209 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G026082P07LogDown + (1 : Rat)) = N3.frac (237633778209) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37244128735 : Int) * 137438953472 * (237633778209 : Int) = (-37244128735 : Int) * 137438953472 * (237633778209 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G026082P07LogDown - (1 : Rat)) / (q11EdgeS004G026082P07LogDown + (1 : Rat))) = N3.frac (-37244128735) (237633778209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G026082P07LogDown = ((q11EdgeS004G026082P07LogDown - (1 : Rat)) / (q11EdgeS004G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G026082P07LogDown = N3.frac (-37244128735) (237633778209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt23 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37244128735 : Int) * 237633778209 = (-37244128735 : Int) * 237633778209 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G026082P07LogDown = q11EdgeS004G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G026082P07LogH0 : Rat := ((450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148 : Rat) / 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423)
def q11EdgeS004G026082P07LogH1 : Rat := ((2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221 : Rat) / 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983)
def q11EdgeS004G026082P07LogH2 : Rat := ((142562212011449662718202993758003015535750759956148616855301351694368 : Rat) / 700284595630867621533763896593502800681460201193842534525309772808715)
def q11EdgeS004G026082P07LogH3 : Rat := ((361220893444934765412820700324799464293827229 : Rat) / 2480208678085678524695071174566277488313682703)
def q11EdgeS004G026082P07LogH4 : Rat := ((711169544480122906876 : Rat) / 6274423616209355916409)
def q11EdgeS004G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P07LogP1 : Rat := ((1387125125229252700225 : Rat) / 56469812545884203247681)
def q11EdgeS004G026082P07LogP2 : Rat := ((1924116113042269985964938106810453715050625 : Rat) / 3188839728967300960322234367299499627831877761)
def q11EdgeS004G026082P07LogP3 : Rat := ((2668989804259381699026734750872648873957608560885863503823890625 : Rat) / 180073181733651674108682144838329291603804051735559508877936798722241)
def q11EdgeS004G026082P07LogP4 : Rat := ((3702222816468893491184629280436894124471954449172960968241312787471859663646312890625 : Rat) / 10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121)
def q11EdgeS004G026082P07LogP5 : Rat := ((5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625 : Rat) / 574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401)
def q11EdgeS004G026082P07LogP6 : Rat := ((7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625 : Rat) / 32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081)
theorem q11EdgeS004G026082P07LogH6_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 6 0 = q11EdgeS004G026082P07LogH6 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G026082P07LogH5_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 5 1 = q11EdgeS004G026082P07LogH5 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56469812545884203247681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH6)) = q11EdgeS004G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 5 0 q11EdgeS004G026082P07LogH6 q11EdgeS004G026082P07LogH5 q11EdgeS004G026082P07LogH6_exact hBridge32
theorem q11EdgeS004G026082P07LogH4_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 4 2 = q11EdgeS004G026082P07LogH4 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH4 = N3.frac (711169544480122906876) (6274423616209355916409) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (1 : Int) * (56469812545884203247681 : Int) = (126102284111750245475 : Int) * 56469812545884203247681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH5) = N3.frac (126102284111750245475) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6274423616209355916409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56469812545884203247681 + (126102284111750245475 : Int) * 9) * (6274423616209355916409 : Int) = (711169544480122906876 : Int) * 9 * 56469812545884203247681 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH5)) = N3.frac (711169544480122906876) (6274423616209355916409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6274423616209355916409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6274423616209355916409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711169544480122906876 : Int) * 6274423616209355916409 = (711169544480122906876 : Int) * 6274423616209355916409 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH5)) = q11EdgeS004G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 4 1 q11EdgeS004G026082P07LogH5 q11EdgeS004G026082P07LogH4 q11EdgeS004G026082P07LogH5_exact hBridge32
theorem q11EdgeS004G026082P07LogH3_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 3 3 = q11EdgeS004G026082P07LogH3 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH3 = N3.frac (361220893444934765412820700324799464293827229) (2480208678085678524695071174566277488313682703) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH4 = N3.frac (711169544480122906876) (6274423616209355916409) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6274423616209355916409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354315525440811217813581596366611069759097529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (711169544480122906876 : Int) * (354315525440811217813581596366611069759097529 : Int) = (986481143446221085605586279741199219247100 : Int) * 56469812545884203247681 * 6274423616209355916409 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH4) = N3.frac (986481143446221085605586279741199219247100) (354315525440811217813581596366611069759097529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (354315525440811217813581596366611069759097529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2480208678085678524695071174566277488313682703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 354315525440811217813581596366611069759097529 + (986481143446221085605586279741199219247100 : Int) * 7) * (2480208678085678524695071174566277488313682703 : Int) = (361220893444934765412820700324799464293827229 : Int) * 7 * 354315525440811217813581596366611069759097529 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH4)) = N3.frac (361220893444934765412820700324799464293827229) (2480208678085678524695071174566277488313682703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2480208678085678524695071174566277488313682703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2480208678085678524695071174566277488313682703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361220893444934765412820700324799464293827229 : Int) * 2480208678085678524695071174566277488313682703 = (361220893444934765412820700324799464293827229 : Int) * 2480208678085678524695071174566277488313682703 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH4)) = q11EdgeS004G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 3 2 q11EdgeS004G026082P07LogH4 q11EdgeS004G026082P07LogH3 q11EdgeS004G026082P07LogH4_exact hBridge32
theorem q11EdgeS004G026082P07LogH2_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 2 4 = q11EdgeS004G026082P07LogH2 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH2 = N3.frac (142562212011449662718202993758003015535750759956148616855301351694368) (700284595630867621533763896593502800681460201193842534525309772808715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH3 = N3.frac (361220893444934765412820700324799464293827229) (2480208678085678524695071174566277488313682703) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2480208678085678524695071174566277488313682703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140056919126173524306752779318700560136292040238768506905061954561743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (361220893444934765412820700324799464293827229 : Int) * (140056919126173524306752779318700560136292040238768506905061954561743 : Int) = (501058577055227682290042887860491079891743943476021990047879426525 : Int) * 56469812545884203247681 * 2480208678085678524695071174566277488313682703 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH3) = N3.frac (501058577055227682290042887860491079891743943476021990047879426525) (140056919126173524306752779318700560136292040238768506905061954561743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140056919126173524306752779318700560136292040238768506905061954561743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (700284595630867621533763896593502800681460201193842534525309772808715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140056919126173524306752779318700560136292040238768506905061954561743 + (501058577055227682290042887860491079891743943476021990047879426525 : Int) * 5) * (700284595630867621533763896593502800681460201193842534525309772808715 : Int) = (142562212011449662718202993758003015535750759956148616855301351694368 : Int) * 5 * 140056919126173524306752779318700560136292040238768506905061954561743 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH3)) = N3.frac (142562212011449662718202993758003015535750759956148616855301351694368) (700284595630867621533763896593502800681460201193842534525309772808715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (700284595630867621533763896593502800681460201193842534525309772808715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (700284595630867621533763896593502800681460201193842534525309772808715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142562212011449662718202993758003015535750759956148616855301351694368 : Int) * 700284595630867621533763896593502800681460201193842534525309772808715 = (142562212011449662718202993758003015535750759956148616855301351694368 : Int) * 700284595630867621533763896593502800681460201193842534525309772808715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH3)) = q11EdgeS004G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 2 3 q11EdgeS004G026082P07LogH3 q11EdgeS004G026082P07LogH2 q11EdgeS004G026082P07LogH3_exact hBridge32
theorem q11EdgeS004G026082P07LogH1_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 1 5 = q11EdgeS004G026082P07LogH1 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH1 = N3.frac (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221) (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH2 = N3.frac (142562212011449662718202993758003015535750759956148616855301351694368) (700284595630867621533763896593502800681460201193842534525309772808715) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (700284595630867621533763896593502800681460201193842534525309772808715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (142562212011449662718202993758003015535750759956148616855301351694368 : Int) * (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) = (39550325237868277376573786257351540450821245277656226283305973477439191355605248584966560 : Int) * 56469812545884203247681 * 700284595630867621533763896593502800681460201193842534525309772808715 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH2) = N3.frac (39550325237868277376573786257351540450821245277656226283305973477439191355605248584966560) (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 + (39550325237868277376573786257351540450821245277656226283305973477439191355605248584966560 : Int) * 3) * (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) = (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221 : Int) * 3 * 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH2)) = N3.frac (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221) (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221 : Int) * 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 = (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221 : Int) * 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH2)) = q11EdgeS004G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 1 4 q11EdgeS004G026082P07LogH2 q11EdgeS004G026082P07LogH1 q11EdgeS004G026082P07LogH2_exact hBridge32
theorem q11EdgeS004G026082P07LogH0_exact : hsum (q11EdgeS004G026082P07LogY ^ 2) 0 6 = q11EdgeS004G026082P07LogH0 := by
  have hBridge1 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt2 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge6 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge8 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G026082P07LogH0 = N3.frac (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148) (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G026082P07LogH1 = N3.frac (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221) (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983) := rfl
  have hInt19 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1387125125229252700225 : Int) * (2675879648174229245208536559786405488929381008433695523800164418211550488898252519796989221 : Int) * (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) = (3711779892072086398359611972283008336683519355080037898184501740338932694530763753668806923250647672739469274725 : Int) * 56469812545884203247681 * 7908987968809082903495888320587161845435679289468117892550575334202333892627941813636067983 := rfl
  have hBridge23 : ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH1) = N3.frac (3711779892072086398359611972283008336683519355080037898184501740338932694530763753668806923250647672739469274725) (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 + (3711779892072086398359611972283008336683519355080037898184501740338932694530763753668806923250647672739469274725 : Int) * 1) * (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) = (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148 : Int) * 1 * 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH1)) = N3.frac (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148) (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148 : Int) * 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 = (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148 : Int) * 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G026082P07LogY ^ 2) * q11EdgeS004G026082P07LogH1)) = q11EdgeS004G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 0 5 q11EdgeS004G026082P07LogH1 q11EdgeS004G026082P07LogH0 q11EdgeS004G026082P07LogH1_exact hBridge32
theorem q11EdgeS004G026082P07LogP0_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P07LogP0 := by
  have hBridge1 : q11EdgeS004G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G026082P07LogP1_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P07LogP1 := by
  have hBridge1 : q11EdgeS004G026082P07LogP1 = N3.frac (1387125125229252700225) (56469812545884203247681) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1387125125229252700225 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 1 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP0 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1387125125229252700225 : Int) * 56469812545884203247681 = (1387125125229252700225 : Int) * 56469812545884203247681 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP0 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 0 q11EdgeS004G026082P07LogP0 q11EdgeS004G026082P07LogP1 q11EdgeS004G026082P07LogP0_exact hBridge19
theorem q11EdgeS004G026082P07LogP2_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P07LogP2 := by
  have hBridge1 : q11EdgeS004G026082P07LogP2 = N3.frac (1924116113042269985964938106810453715050625) (3188839728967300960322234367299499627831877761) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP1 = N3.frac (1387125125229252700225) (56469812545884203247681) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3188839728967300960322234367299499627831877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1387125125229252700225 : Int) * (1387125125229252700225 : Int) * (3188839728967300960322234367299499627831877761 : Int) = (1924116113042269985964938106810453715050625 : Int) * 56469812545884203247681 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP1 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (1924116113042269985964938106810453715050625) (3188839728967300960322234367299499627831877761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3188839728967300960322234367299499627831877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3188839728967300960322234367299499627831877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1924116113042269985964938106810453715050625 : Int) * 3188839728967300960322234367299499627831877761 = (1924116113042269985964938106810453715050625 : Int) * 3188839728967300960322234367299499627831877761 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP1 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 1 q11EdgeS004G026082P07LogP1 q11EdgeS004G026082P07LogP2 q11EdgeS004G026082P07LogP1_exact hBridge19
theorem q11EdgeS004G026082P07LogP3_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P07LogP3 := by
  have hBridge1 : q11EdgeS004G026082P07LogP3 = N3.frac (2668989804259381699026734750872648873957608560885863503823890625) (180073181733651674108682144838329291603804051735559508877936798722241) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP2 = N3.frac (1924116113042269985964938106810453715050625) (3188839728967300960322234367299499627831877761) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (3188839728967300960322234367299499627831877761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180073181733651674108682144838329291603804051735559508877936798722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1924116113042269985964938106810453715050625 : Int) * (1387125125229252700225 : Int) * (180073181733651674108682144838329291603804051735559508877936798722241 : Int) = (2668989804259381699026734750872648873957608560885863503823890625 : Int) * 3188839728967300960322234367299499627831877761 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP2 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (2668989804259381699026734750872648873957608560885863503823890625) (180073181733651674108682144838329291603804051735559508877936798722241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180073181733651674108682144838329291603804051735559508877936798722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180073181733651674108682144838329291603804051735559508877936798722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2668989804259381699026734750872648873957608560885863503823890625 : Int) * 180073181733651674108682144838329291603804051735559508877936798722241 = (2668989804259381699026734750872648873957608560885863503823890625 : Int) * 180073181733651674108682144838329291603804051735559508877936798722241 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP2 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 2 q11EdgeS004G026082P07LogP2 q11EdgeS004G026082P07LogP3 q11EdgeS004G026082P07LogP2_exact hBridge19
theorem q11EdgeS004G026082P07LogP4_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P07LogP4 := by
  have hBridge1 : q11EdgeS004G026082P07LogP4 = N3.frac (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625) (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP3 = N3.frac (2668989804259381699026734750872648873957608560885863503823890625) (180073181733651674108682144838329291603804051735559508877936798722241) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (180073181733651674108682144838329291603804051735559508877936798722241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2668989804259381699026734750872648873957608560885863503823890625 : Int) * (1387125125229252700225 : Int) * (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 : Int) = (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625 : Int) * 180073181733651674108682144838329291603804051735559508877936798722241 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP3 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625) (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625 : Int) * 10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 = (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625 : Int) * 10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP3 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 3 q11EdgeS004G026082P07LogP3 q11EdgeS004G026082P07LogP4 q11EdgeS004G026082P07LogP3_exact hBridge19
theorem q11EdgeS004G026082P07LogP5_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P07LogP5 := by
  have hBridge1 : q11EdgeS004G026082P07LogP5 = N3.frac (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625) (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP4 = N3.frac (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625) (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3702222816468893491184629280436894124471954449172960968241312787471859663646312890625 : Int) * (1387125125229252700225 : Int) * (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 : Int) = (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625 : Int) * 10168698817040249447351856412183493801274444800744723004707882572545857861950210903246373121 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP4 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625) (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625 : Int) * 574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 = (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625 : Int) * 574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP4 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 4 q11EdgeS004G026082P07LogP4 q11EdgeS004G026082P07LogP5 q11EdgeS004G026082P07LogP4_exact hBridge19
theorem q11EdgeS004G026082P07LogP6_exact : (q11EdgeS004G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P07LogP6 := by
  have hBridge1 : q11EdgeS004G026082P07LogP6 = N3.frac (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625) (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081) := rfl
  have hBridge2 : q11EdgeS004G026082P07LogP5 = N3.frac (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625) (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401) := rfl
  have hBridge3 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hInt4 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge8 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge10 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge9.trans hBridge8
  have hInt11 : (574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5135446287921010520081263721276690313575682120050982439447955850513853195844595103290491952666006337890625 : Int) * (1387125125229252700225 : Int) * (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 : Int) = (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625 : Int) * 574224516033817334530716109639201025965914409792592580583411930363722419303888726439378405530969942524672503982401 * 56469812545884203247681 := rfl
  have hBridge15 : (q11EdgeS004G026082P07LogP5 * (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625) (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625 : Int) * 32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 = (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625 : Int) * 32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 := rfl
  have hBridge19 : (q11EdgeS004G026082P07LogP5 * (q11EdgeS004G026082P07LogY ^ 2)) = q11EdgeS004G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07LogY ^ 2) 5 q11EdgeS004G026082P07LogP5 q11EdgeS004G026082P07LogP6 q11EdgeS004G026082P07LogP5_exact hBridge19
def q11EdgeS004G026082P07LogPositive : QI := ⟨((414608104889 : Rat) / 1099511627776), ((207304052523 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P07LogPositive_exact : logPos q11EdgeS004G026082P07LogArgument q11EdgeS004G026082P07LogK = q11EdgeS004G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G026082P07LogArgument q11EdgeS004G026082P07LogK q11EdgeS004G026082P07LogDown q11EdgeS004G026082P07LogUp q11EdgeS004G026082P07LogY q11EdgeS004G026082P07LogH0 q11EdgeS004G026082P07LogP6 q11EdgeS004G026082P07LogPositive
    q11EdgeS004G026082P07LogDown_exact q11EdgeS004G026082P07LogUp_exact q11EdgeS004G026082P07LogY_exact q11EdgeS004G026082P07LogH0_exact q11EdgeS004G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07LogDown = N3.frac (100194824737) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G026082P07LogUp = N3.frac (801558597897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G026082P07LogY = N3.frac (-37244128735) (237633778209) := rfl
  have hBridge7 : q11EdgeS004G026082P07LogH0 = N3.frac (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148) (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423) := rfl
  have hBridge8 : q11EdgeS004G026082P07LogP6 = N3.frac (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625) (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (100194824737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100194824736 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (237633778209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237633778208 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37244128735 : Int) * 1 < (0 : Int) * 237633778209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37244128734 rfl
  have hBridge16 : q11EdgeS004G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G026082P07LogY) = N3.frac (37244128735) (237633778209) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37244128735) (237633778209))
  have hInt18 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37244128735 : Int) * (450330847918374457700027697247217139643505838082652045018616003134345258819777550984296455669560602969706972372148 : Int) * (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) = (-16772180073213645074515643569340960269381203440274358334884349892266718319420689272922163158361335717887989784255368440472780 : Int) * 237633778209 * 446619068026302371301668085274934131306822318727572007120431501394006326125246787230627648746309955296967503097423 := rfl
  have hBridge22 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0) = N3.frac (-16772180073213645074515643569340960269381203440274358334884349892266718319420689272922163158361335717887989784255368440472780) (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16772180073213645074515643569340960269381203440274358334884349892266718319420689272922163158361335717887989784255368440472780 : Int) * (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) = (-33544360146427290149031287138681920538762406880548716669768699784533436638841378545844326316722671435775979568510736880945560 : Int) * 1 * 106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) = N3.frac (-33544360146427290149031287138681920538762406880548716669768699784533436638841378545844326316722671435775979568510736880945560) (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7705596249305887892510655496713865019378411028031176159200005129031827319761633433113226991998159255497997473315262393922780376943622096432596992929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37244128735 : Int) * (7123506575240532636160382412773155505337970296474311123609991029046011365604470762142830738054486187414640279981514511962890625 : Int) * (7705596249305887892510655496713865019378411028031176159200005129031827319761633433113226991998159255497997473315262393922780376943622096432596992929 : Int) = (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 237633778209 * 32426350779680742943696246000353323530060471496811104086248565113524716217047930550303372725845205203935063413808259785512706370268062081 := rfl
  have hBridge32 : ((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) = N3.frac (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375) (7705596249305887892510655496713865019378411028031176159200005129031827319761633433113226991998159255497997473315262393922780376943622096432596992929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (237633778209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37244128735 : Int) * (-37244128735 : Int) * (56469812545884203247681 : Int) = (1387125125229252700225 : Int) * 237633778209 * 237633778209 := rfl
  have hBridge37 : (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) = N3.frac (1387125125229252700225) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G026082P07LogY ^ 2) = (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogY) := pow_two q11EdgeS004G026082P07LogY
  have hBridge39 : (q11EdgeS004G026082P07LogY ^ 2) = N3.frac (1387125125229252700225) (56469812545884203247681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56469812545884203247681 - (1387125125229252700225 : Int) * 1) * (56469812545884203247681 : Int) = (55082687420654950547456 : Int) * 1 * 56469812545884203247681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2)) = N3.frac (55082687420654950547456) (56469812545884203247681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7705596249305887892510655496713865019378411028031176159200005129031827319761633433113226991998159255497997473315262393922780376943622096432596992929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56469812545884203247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7516315894362270692150627669763684907984525832027725732466121339306770160743472023329049612584228180884639633783117869830899253107850338903370235904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (55082687420654950547456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 56469812545884203247681 * (7516315894362270692150627669763684907984525832027725732466121339306770160743472023329049612584228180884639633783117869830899253107850338903370235904 : Int) = (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 7705596249305887892510655496713865019378411028031176159200005129031827319761633433113226991998159255497997473315262393922780376943622096432596992929 * (55082687420654950547456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))) = N3.frac (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375) (7516315894362270692150627669763684907984525832027725732466121339306770160743472023329049612584228180884639633783117869830899253107850338903370235904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7516315894362270692150627669763684907984525832027725732466121339306770160743472023329049612584228180884639633783117869830899253107850338903370235904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) = (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 1 * 7516315894362270692150627669763684907984525832027725732466121339306770160743472023329049612584228180884639633783117869830899253107850338903370235904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2)))) = N3.frac (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375) (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((801558597897 : Int) * 137438953472 - (100194824737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (801558597896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (100194824737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (801558597896 : Int) = (1 : Int) * 1099511627776 * (100194824737 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) / q11EdgeS004G026082P07LogDown) = N3.frac (1) (801558597896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-33544360146427290149031287138681920538762406880548716669768699784533436638841378545844326316722671435775979568510736880945560 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 - (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407) * (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) = (-1187815824697006492412041252904911995447675981099631881500014096822914357820844565877206827531787705190552003064817711768922778451016608819681213535 : Int) * 106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) = N3.frac (-1187815824697006492412041252904911995447675981099631881500014096822914357820844565877206827531787705190552003064817711768922778451016608819681213535) (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1187815824697006492412041252904911995447675981099631881500014096822914357820844565877206827531787705190552003064817711768922778451016608819681213535 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952) * (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Int) = (675745373006128948445646750288925035762612782235001683505795600896129000662276999131540671550069473600061771169411192909307203089529107184978103955213620645373717 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogK : Rat) * L2.lo)) = N3.frac (675745373006128948445646750288925035762612782235001683505795600896129000662276999131540671550069473600061771169411192909307203089529107184978103955213620645373717) (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-33544360146427290149031287138681920538762406880548716669768699784533436638841378545844326316722671435775979568510736880945560 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 + (265308795932877361091126198688153311992981345405495360108173003817984771538846060156791152465416347008350199411347969903816595980224609375 : Int) * 106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407) * (536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136 : Int) = (-169687974880912700078040932960379942581624193873381312955574768086652621454982146114216386745457914322817044149731044706603834091911916694175999255 : Int) * 106131776555272621080271360407957396146049498217078953433133588154640173624389817392152784014043776824208280361333537701455407 * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) = N3.frac (-169687974880912700078040932960379942581624193873381312955574768086652621454982146114216386745457914322817044149731044706603834091911916694175999255) (536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (801558597896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-169687974880912700078040932960379942581624193873381312955574768086652621454982146114216386745457914322817044149731044706603834091911916694175999255 : Int) * 801558597896 + (1 : Int) * 536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136) * (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) = (-1187815824161700337592753411871075951038433978700552172049073571209074703150235236711193970666328401483283850036059397806570907824661581588367623073 : Int) * 536879706740162192296473404983120350570323273716266123747580095664769297195962287380646400898873441491759973841651276416492803793417881350240731136 * 801558597896 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) / q11EdgeS004G026082P07LogDown)) = N3.frac (-1187815824161700337592753411871075951038433978700552172049073571209074703150235236711193970666328401483283850036059397806570907824661581588367623073) (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1187815824161700337592753411871075951038433978700552172049073571209074703150235236711193970666328401483283850036059397806570907824661581588367623073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952) * (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Int) = (675745373261382814080110060044735382249332541333990002857436678190408822790974580344378959831429641923069678004514431993929677017621389559469337823123016420907243 : Int) * 3758157947181135346075313834881842453992262916013862866233060669653385080371736011664524806292114090442319816891558934915449626553925169451685117952 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) / q11EdgeS004G026082P07LogDown)) + ((q11EdgeS004G026082P07LogK : Rat) * L2.hi)) = N3.frac (675745373261382814080110060044735382249332541333990002857436678190408822790974580344378959831429641923069678004514431993929677017621389559469337823123016420907243) (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (414608104889 : Int) * 1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 ≤ (675745373006128948445646750288925035762612782235001683505795600896129000662276999131540671550069473600061771169411192909307203089529107184978103955213620645373717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179941073232058480242382057712507408776966703111317320417693864013632148299641508345192496116944151421871335715132470270366880455090310550207837601415222517563392 rfl
  have hInt115 : (675745373006128948445646750288925035762612782235001683505795600896129000662276999131540671550069473600061771169411192909307203089529107184978103955213620645373717 : Int) * 1099511627776 < ((414608104889 : Int)+1) * 1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612088282380284042414685162442179735498823948216704142133928846049055287027762519433683239305244650554485083319615099250320998417745406389568162398584777482436607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogK : Rat) * L2.lo))) = N3.frac (414608104889) 1099511627776 := root129_rdn_cert (414608104889 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((414608105046 : Int)-1) * 1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 < (675745373261382814080110060044735382249332541333990002857436678190408822790974580344378959831429641923069678004514431993929677017621389559469337823123016420907243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277954897571765659499430853137117995424859221073370995104392096590415119386395832136441922415266839893188789237872144151923944212609437892912156842900309638381567 rfl
  have hInt119 : (675745373261382814080110060044735382249332541333990002857436678190408822790974580344378959831429641923069678004514431993929677017621389559469337823123016420907243 : Int) * 1099511627776 ≤ (414608105046 : Int) * 1792029355612342522657067220154687144275790651328021462551622710062687435327404027778875735422188801976356419034747569520687878872835716939776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514074458040576863157636367017569148850931430254650467447230613472272315941008195642433813006921962083167629796875425368763934660226279046863843157099690361618432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) / q11EdgeS004G026082P07LogDown)) + ((q11EdgeS004G026082P07LogK : Rat) * L2.hi))) = N3.frac (414608105046) 1099511627776 := root129_rup_cert (414608105046 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G026082P07LogPositive.lo = N3.frac (414608104889) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G026082P07LogPositive.hi = N3.frac (207304052523) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (414608104889 : Int) * 1099511627776 = (414608104889 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogK : Rat) * L2.lo))) = q11EdgeS004G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (414608105046 : Int) * 549755813888 = (207304052523 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G026082P07LogY * q11EdgeS004G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G026082P07LogY) * q11EdgeS004G026082P07LogP6) / ((1 : Rat) - (q11EdgeS004G026082P07LogY ^ 2))))) + ((q11EdgeS004G026082P07LogUp - q11EdgeS004G026082P07LogDown) / q11EdgeS004G026082P07LogDown)) + ((q11EdgeS004G026082P07LogK : Rat) * L2.hi))) = q11EdgeS004G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G026082P07LogValue : QI := ⟨((414608104889 : Rat) / 1099511627776), ((207304052523 : Rat) / 549755813888)⟩
theorem q11EdgeS004G026082P07LogValue_exact : logI q11EdgeS004G026082P07LogArgument = q11EdgeS004G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G026082P07LogArgument q11EdgeS004G026082P07LogK q11EdgeS004G026082P07LogPositive q11EdgeS004G026082P07LogValue q11EdgeS004G026082P07LogK_exact q11EdgeS004G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07LogArgument = N3.frac (824339609628194746374543306872753547653849) (565380365453414180261965817041094906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (565380365453414180261965817041094906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565380365453414180261965817041094906640624 rfl
  have hInt7 : (0 : Int) * 565380365453414180261965817041094906640625 < (824339609628194746374543306872753547653849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824339609628194746374543306872753547653848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P07LogPositive.lo = N3.frac (414608104889) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G026082P07LogPositive.hi = N3.frac (207304052523) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G026082P07LogValue.lo = N3.frac (414608104889) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G026082P07LogValue.hi = N3.frac (207304052523) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (414608104889 : Int) * 1099511627776 = (414608104889 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G026082P07LogPositive.lo = q11EdgeS004G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207304052523 : Int) * 549755813888 = (207304052523 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G026082P07LogPositive.hi = q11EdgeS004G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G026082P07AtanMagnitude : Rat := ((639029432042467911707 : Rat) / 644965886393750000000)
def q11EdgeS004G026082P07AtanReduced : Rat := ((639029432042467911707 : Rat) / 644965886393750000000)
def q11EdgeS004G026082P07AtanRatio : Rat := ((621220068988621646828 : Rat) / 4496951841702403735121)
def q11EdgeS004G026082P07AtanDown : Rat := ((151889260393 : Rat) / 1099511627776)
def q11EdgeS004G026082P07AtanUp : Rat := ((75944630197 : Rat) / 549755813888)
def q11EdgeS004G026082P07AtanIndex : Nat := 3
theorem q11EdgeS004G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G026082P07AtanArgument = q11EdgeS004G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G026082P07AtanArgument = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt5 : (0 : Int) * 644965886393750000000 ≤ (639029432042467911707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639029432042467911707 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G026082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P07AtanMagnitude = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hInt8 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (639029432042467911707 : Int) * 644965886393750000000 = (639029432042467911707 : Int) * 644965886393750000000 := rfl
  have hBridge11 : q11EdgeS004G026082P07AtanArgument = q11EdgeS004G026082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G026082P07AtanMagnitude = q11EdgeS004G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G026082P07AtanMagnitude = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (639029432042467911707 : Int) * 1 ≤ (1 : Int) * 644965886393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5936454351282088293 rfl
  have hBridge6 : q11EdgeS004G026082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G026082P07AtanReduced = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hInt8 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (639029432042467911707 : Int) * 644965886393750000000 = (639029432042467911707 : Int) * 644965886393750000000 := rfl
  have hBridge11 : q11EdgeS004G026082P07AtanMagnitude = q11EdgeS004G026082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G026082P07AtanIndex_exact : atIdx q11EdgeS004G026082P07AtanReduced = q11EdgeS004G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G026082P07AtanReduced = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt12 : (1 : Int) * 644965886393750000000 ≤ (639029432042467911707 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4467269569945993293656 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt24 : (3 : Int) * 644965886393750000000 ≤ (639029432042467911707 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3177337797158493293656 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt36 : (5 : Int) * 644965886393750000000 ≤ (639029432042467911707 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1887406024370993293656 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G026082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G026082P07AtanIndex]
theorem q11EdgeS004G026082P07AtanRatio_exact : (q11EdgeS004G026082P07AtanReduced - (q11EdgeS004G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G026082P07AtanReduced * ((q11EdgeS004G026082P07AtanIndex : Rat) / 4)) = q11EdgeS004G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G026082P07AtanReduced = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G026082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G026082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G026082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((639029432042467911707 : Int) * 4 - (3 : Int) * 644965886393750000000) * (644965886393750000000 : Int) = (155305017247155411707 : Int) * 644965886393750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G026082P07AtanReduced - ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (155305017247155411707) (644965886393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (639029432042467911707 : Int) * (3 : Int) * (2579863545575000000000 : Int) = (1917088296127403735121 : Int) * 644965886393750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G026082P07AtanReduced * ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1917088296127403735121) (2579863545575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2579863545575000000000 + (1917088296127403735121 : Int) * 1) * (2579863545575000000000 : Int) = (4496951841702403735121 : Int) * 1 * 2579863545575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G026082P07AtanReduced * ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4496951841702403735121) (2579863545575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (644965886393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2579863545575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4496951841702403735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4496951841702403735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (155305017247155411707 : Int) * 2579863545575000000000 * (4496951841702403735121 : Int) = (621220068988621646828 : Int) * 644965886393750000000 * (4496951841702403735121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P07AtanReduced - ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P07AtanReduced * ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (621220068988621646828) (4496951841702403735121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G026082P07AtanRatio = N3.frac (621220068988621646828) (4496951841702403735121) := rfl
  have hInt35 : (4496951841702403735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4496951841702403735121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (621220068988621646828 : Int) * 4496951841702403735121 = (621220068988621646828 : Int) * 4496951841702403735121 := rfl
  have hBridge38 : ((q11EdgeS004G026082P07AtanReduced - ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G026082P07AtanReduced * ((q11EdgeS004G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G026082P07AtanDown_exact : rdn q11EdgeS004G026082P07AtanRatio = q11EdgeS004G026082P07AtanDown := by
  have hBridge1 : q11EdgeS004G026082P07AtanRatio = N3.frac (621220068988621646828) (4496951841702403735121) := rfl
  have hInt2 : 0 < (4496951841702403735121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (151889260393 : Int) * 4496951841702403735121 ≤ (621220068988621646828 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1681087588634698731975 rfl
  have hInt4 : (621220068988621646828 : Int) * 1099511627776 < ((151889260393 : Int)+1) * 4496951841702403735121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2815864253067705003145 rfl
  have hBridge5 : (rdn q11EdgeS004G026082P07AtanRatio) = N3.frac (151889260393) 1099511627776 := root129_rdn_cert (151889260393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151889260393 : Int) * 1099511627776 = (151889260393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G026082P07AtanRatio) = q11EdgeS004G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G026082P07AtanUp_exact : rup q11EdgeS004G026082P07AtanRatio = q11EdgeS004G026082P07AtanUp := by
  have hBridge1 : q11EdgeS004G026082P07AtanRatio = N3.frac (621220068988621646828) (4496951841702403735121) := rfl
  have hInt2 : 0 < (4496951841702403735121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((151889260394 : Int)-1) * 4496951841702403735121 < (621220068988621646828 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681087588634698731974 rfl
  have hInt4 : (621220068988621646828 : Int) * 1099511627776 ≤ (151889260394 : Int) * 4496951841702403735121 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2815864253067705003146 rfl
  have hBridge5 : (rup q11EdgeS004G026082P07AtanRatio) = N3.frac (151889260394) 1099511627776 := root129_rup_cert (151889260394 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G026082P07AtanUp = N3.frac (75944630197) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (151889260394 : Int) * 549755813888 = (75944630197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G026082P07AtanRatio) = q11EdgeS004G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G026082P07AtanH0 : Rat := ((8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G026082P07AtanH1 : Rat := ((2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G026082P07AtanH2 : Rat := ((1207978783822394174390001818327213959437094374200007676590453614219902540213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G026082P07AtanH3 : Rat := ((142574637197017107747893799695717419628058887140639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G026082P07AtanH4 : Rat := ((13090550888956327895137895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G026082P07AtanP1 : Rat := ((23070347422732558514449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G026082P07AtanP2 : Rat := ((532240930205582804955101915778047725741773601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G026082P07AtanP3 : Rat := ((12278983172441146819463819940181512449325450189512823267731045260849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G026082P07AtanP4 : Rat := ((283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G026082P07AtanP5 : Rat := ((6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G026082P07AtanP6 : Rat := ((150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G026082P07AtanH6_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 6 0 = q11EdgeS004G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G026082P07AtanH5_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 5 1 = q11EdgeS004G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23070347422732558514449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH6)) = q11EdgeS004G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 5 0 q11EdgeS004G026082P07AtanH6 q11EdgeS004G026082P07AtanH5 q11EdgeS004G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0692c1b793b2e519 : q11EdgeS004G026082P07AtanH4 = N3.frac (13090550888956327895137895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanH4_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 4 2 = q11EdgeS004G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH4 = N3.frac (13090550888956327895137895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0692c1b793b2e519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23070347422732558514449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23070347422732558514449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH5) = N3.frac (-23070347422732558514449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23070347422732558514449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13090550888956327895137895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH5)) = N3.frac (13090550888956327895137895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13090550888956327895137895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13090550888956327895137895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH5)) = q11EdgeS004G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 4 1 q11EdgeS004G026082P07AtanH5 q11EdgeS004G026082P07AtanH4 q11EdgeS004G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b35371768afbe804 : q11EdgeS004G026082P07AtanH3 = N3.frac (142574637197017107747893799695717419628058887140639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanH3_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 3 3 = q11EdgeS004G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH3 = N3.frac (142574637197017107747893799695717419628058887140639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b35371768afbe804
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH4 = N3.frac (13090550888956327895137895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0692c1b793b2e519
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23070347422732558514449 : Int) * (13090550888956327895137895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-302003556963183022038714106170657045411204944855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH4) = N3.frac (-302003556963183022038714106170657045411204944855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-302003556963183022038714106170657045411204944855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142574637197017107747893799695717419628058887140639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH4)) = N3.frac (142574637197017107747893799695717419628058887140639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142574637197017107747893799695717419628058887140639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142574637197017107747893799695717419628058887140639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH4)) = q11EdgeS004G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 3 2 q11EdgeS004G026082P07AtanH4 q11EdgeS004G026082P07AtanH3 q11EdgeS004G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b758990906232ad : q11EdgeS004G026082P07AtanH2 = N3.frac (1207978783822394174390001818327213959437094374200007676590453614219902540213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanH2_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 2 4 = q11EdgeS004G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH2 = N3.frac (1207978783822394174390001818327213959437094374200007676590453614219902540213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b758990906232ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH3 = N3.frac (142574637197017107747893799695717419628058887140639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b35371768afbe804
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23070347422732558514449 : Int) * (142574637197017107747893799695717419628058887140639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3289246413805233202244669937525714406270393266959252277563896655176592911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH3) = N3.frac (-3289246413805233202244669937525714406270393266959252277563896655176592911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3289246413805233202244669937525714406270393266959252277563896655176592911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1207978783822394174390001818327213959437094374200007676590453614219902540213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH3)) = N3.frac (1207978783822394174390001818327213959437094374200007676590453614219902540213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1207978783822394174390001818327213959437094374200007676590453614219902540213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1207978783822394174390001818327213959437094374200007676590453614219902540213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH3)) = q11EdgeS004G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 2 3 q11EdgeS004G026082P07AtanH3 q11EdgeS004G026082P07AtanH2 q11EdgeS004G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fad0d59e6161fa79 : q11EdgeS004G026082P07AtanH1 = N3.frac (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanH1_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 1 5 = q11EdgeS004G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH1 = N3.frac (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad0d59e6161fa79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH2 = N3.frac (1207978783822394174390001818327213959437094374200007676590453614219902540213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b758990906232ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23070347422732558514449 : Int) * (1207978783822394174390001818327213959437094374200007676590453614219902540213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-27868490222072581890369039662270204494334175407310063613037754224996209842702210627753996764037637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH2) = N3.frac (-27868490222072581890369039662270204494334175407310063613037754224996209842702210627753996764037637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-27868490222072581890369039662270204494334175407310063613037754224996209842702210627753996764037637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH2)) = N3.frac (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH2)) = q11EdgeS004G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 1 4 q11EdgeS004G026082P07AtanH2 q11EdgeS004G026082P07AtanH1 q11EdgeS004G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3dda40403ea54ff1 : q11EdgeS004G026082P07AtanH0 = N3.frac (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanH0_exact : hsum (-q11EdgeS004G026082P07AtanDown ^ 2) 0 6 = q11EdgeS004G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge8 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (-23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G026082P07AtanH0 = N3.frac (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dda40403ea54ff1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G026082P07AtanH1 = N3.frac (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad0d59e6161fa79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23070347422732558514449 : Int) * (2439196536266578563275881030963562487871789547914623885675795302809667573433937624648767213647707643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-56273111523995844453088776962430254173003172170422829367795709071547956276911500759514782306808743913323728055390343233707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH1) = N3.frac (-56273111523995844453088776962430254173003172170422829367795709071547956276911500759514782306808743913323728055390343233707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-56273111523995844453088776962430254173003172170422829367795709071547956276911500759514782306808743913323728055390343233707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH1)) = N3.frac (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G026082P07AtanDown ^ 2)) * q11EdgeS004G026082P07AtanH1)) = q11EdgeS004G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G026082P07AtanDown ^ 2) 0 5 q11EdgeS004G026082P07AtanH1 q11EdgeS004G026082P07AtanH0 q11EdgeS004G026082P07AtanH1_exact hBridge33
theorem q11EdgeS004G026082P07AtanP0_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_887129c45dcf23ad : q11EdgeS004G026082P07AtanP1 = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP1_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP1 = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_887129c45dcf23ad
  have hBridge2 : q11EdgeS004G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP0 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23070347422732558514449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23070347422732558514449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP0 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 0 q11EdgeS004G026082P07AtanP0 q11EdgeS004G026082P07AtanP1 q11EdgeS004G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5eba15ccc6a21552 : q11EdgeS004G026082P07AtanP2 = N3.frac (532240930205582804955101915778047725741773601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP2_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP2 = N3.frac (532240930205582804955101915778047725741773601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eba15ccc6a21552
  have hBridge2 : q11EdgeS004G026082P07AtanP1 = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_887129c45dcf23ad
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23070347422732558514449 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (532240930205582804955101915778047725741773601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP1 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (532240930205582804955101915778047725741773601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (532240930205582804955101915778047725741773601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (532240930205582804955101915778047725741773601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP1 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 1 q11EdgeS004G026082P07AtanP1 q11EdgeS004G026082P07AtanP2 q11EdgeS004G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f844210db0375f0 : q11EdgeS004G026082P07AtanP3 = N3.frac (12278983172441146819463819940181512449325450189512823267731045260849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP3_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP3 = N3.frac (12278983172441146819463819940181512449325450189512823267731045260849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f844210db0375f0
  have hBridge2 : q11EdgeS004G026082P07AtanP2 = N3.frac (532240930205582804955101915778047725741773601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eba15ccc6a21552
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (532240930205582804955101915778047725741773601 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12278983172441146819463819940181512449325450189512823267731045260849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP2 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (12278983172441146819463819940181512449325450189512823267731045260849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12278983172441146819463819940181512449325450189512823267731045260849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12278983172441146819463819940181512449325450189512823267731045260849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP2 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 2 q11EdgeS004G026082P07AtanP2 q11EdgeS004G026082P07AtanP3 q11EdgeS004G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01d531801baf78ea : q11EdgeS004G026082P07AtanP4 = N3.frac (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP4_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP4 = N3.frac (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01d531801baf78ea
  have hBridge2 : q11EdgeS004G026082P07AtanP3 = N3.frac (12278983172441146819463819940181512449325450189512823267731045260849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f844210db0375f0
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12278983172441146819463819940181512449325450189512823267731045260849 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP3 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP3 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 3 q11EdgeS004G026082P07AtanP3 q11EdgeS004G026082P07AtanP4 q11EdgeS004G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_462227b0b1a0ff05 : q11EdgeS004G026082P07AtanP5 = N3.frac (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP5_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP5 = N3.frac (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_462227b0b1a0ff05
  have hBridge2 : q11EdgeS004G026082P07AtanP4 = N3.frac (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01d531801baf78ea
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (283280407786104066644888393490187067081438498221908424893598195155037980996443525140507201 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP4 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP4 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 4 q11EdgeS004G026082P07AtanP4 q11EdgeS004G026082P07AtanP5 q11EdgeS004G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_92e34e14a1dff92a : q11EdgeS004G026082P07AtanP6 = N3.frac (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanP6_exact : (q11EdgeS004G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G026082P07AtanP6 = N3.frac (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92e34e14a1dff92a
  have hBridge2 : q11EdgeS004G026082P07AtanP5 = N3.frac (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_462227b0b1a0ff05
  have hBridge3 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (151889260393 : Int) * (151889260393 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23070347422732558514449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G026082P07AtanDown ^ 2) = (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanDown) := pow_two q11EdgeS004G026082P07AtanDown
  have hBridge10 : (q11EdgeS004G026082P07AtanDown ^ 2) = N3.frac (23070347422732558514449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6535377425678774156044912466240755918494579321625647510523502509584655159926468083990819453892040561158947047249 : Int) * (23070347422732558514449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G026082P07AtanP5 * (q11EdgeS004G026082P07AtanDown ^ 2)) = N3.frac (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G026082P07AtanP5 * (q11EdgeS004G026082P07AtanDown ^ 2)) = q11EdgeS004G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G026082P07AtanDown ^ 2) 5 q11EdgeS004G026082P07AtanP5 q11EdgeS004G026082P07AtanP6 q11EdgeS004G026082P07AtanP5_exact hBridge19
def q11EdgeS004G026082P07AtanSeries : QI := ⟨((1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979 : Rat) / (3465 * 2 ^ 520)), ((1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G026082P07AtanShifted : QI := ⟨((885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Rat) / (330448150634765625 * 2 ^ 520)), ((885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G026082P07AtanPositive : QI := ⟨((885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Rat) / (330448150634765625 * 2 ^ 520)), ((885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G026082P07AtanValue : QI := ⟨((214617735305 : Rat) / 274877906944), ((858470941223 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_be3edb1054bf0d34 : q11EdgeS004G026082P07AtanSeries.lo = N3.frac (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf6f85e19a27cf03 : q11EdgeS004G026082P07AtanSeries.hi = N3.frac (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanSeries_exact : atser q11EdgeS004G026082P07AtanRatio = q11EdgeS004G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G026082P07AtanRatio q11EdgeS004G026082P07AtanDown q11EdgeS004G026082P07AtanUp q11EdgeS004G026082P07AtanH0 q11EdgeS004G026082P07AtanP6 q11EdgeS004G026082P07AtanSeries
    q11EdgeS004G026082P07AtanDown_exact q11EdgeS004G026082P07AtanUp_exact q11EdgeS004G026082P07AtanH0_exact q11EdgeS004G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07AtanDown = N3.frac (151889260393) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G026082P07AtanUp = N3.frac (75944630197) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G026082P07AtanH0 = N3.frac (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3dda40403ea54ff1
  have hBridge7 : q11EdgeS004G026082P07AtanP6 = N3.frac (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92e34e14a1dff92a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (151889260393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151889260393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G026082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (151889260393 : Int) * (8891222716047142418704671154028005890379427399982836642590438961341796054011443238632206366808868842012080762830179721314133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1350481242329841114498189630679595597498378661926232038537201057451416521522043994274346430004344752006157313037259243329670519388034269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) = N3.frac (1350481242329841114498189630679595597498378661926232038537201057451416521522043994274346430004344752006157313037259243329670519388034269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (151889260393 : Int) * (150773427749092850329349744732976720125166229192871959445795882512413691552290249039024557035449411884950070028443329920775782452200801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22900864427727135813209179188115181297098456938286047267770626768055238251124198011803218962278855853571890144353813854780720881450647539012174793 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) = N3.frac (22900864427727135813209179188115181297098456938286047267770626768055238251124198011803218962278855853571890144353813854780720881450647539012174793) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22900864427727135813209179188115181297098456938286047267770626768055238251124198011803218962278855853571890144353813854780720881450647539012174793 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1761604955979010447169936860624244715161419764483542097520817443696556788548015231677170689406065834890145395719524142675440067803895964539398061 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat)) = N3.frac (1761604955979010447169936860624244715161419764483542097520817443696556788548015231677170689406065834890145395719524142675440067803895964539398061) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1350481242329841114498189630679595597498378661926232038537201057451416521522043994274346430004344752006157313037259243329670519388034269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1761604955979010447169936860624244715161419764483542097520817443696556788548015231677170689406065834890145395719524142675440067803895964539398061 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) - ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat))) = N3.frac (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1350481242329841114498189630679595597498378661926232038537201057451416521522043994274346430004344752006157313037259243329670519388034269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1761604955979010447169936860624244715161419764483542097520817443696556788548015231677170689406065834890145395719524142675440067803895964539398061 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1632631642763889770086425466024861061588423244358587548234521120457904293692913907304323077855343264680287736715829833872660597448685091727023707455657308226709 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) + ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat))) = N3.frac (1632631642763889770086425466024861061588423244358587548234521120457904293692913907304323077855343264680287736715829833872660597448685091727023707455657308226709) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75944630197 : Int) * 1099511627776 - (151889260393 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G026082P07AtanUp - q11EdgeS004G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1632631642763889770086425466024861061588423244358587548234521120457904293692913907304323077855343264680287736715829833872660597448685091727023707455657308226709 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) + ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P07AtanUp - q11EdgeS004G026082P07AtanDown)) = N3.frac (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G026082P07AtanSeries.lo = N3.frac (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be3edb1054bf0d34
  have hBridge52 : q11EdgeS004G026082P07AtanSeries.hi = N3.frac (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf6f85e19a27cf03
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) - ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat))) = q11EdgeS004G026082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanH0) + ((q11EdgeS004G026082P07AtanDown * q11EdgeS004G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G026082P07AtanUp - q11EdgeS004G026082P07AtanDown)) = q11EdgeS004G026082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7068dee3ea34623 : q11EdgeS004G026082P07AtanShifted.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03234dc47077362f : q11EdgeS004G026082P07AtanShifted.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanShifted_exact : atanS q11EdgeS004G026082P07AtanReduced = q11EdgeS004G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G026082P07AtanReduced q11EdgeS004G026082P07AtanRatio q11EdgeS004G026082P07AtanIndex q11EdgeS004G026082P07AtanSeries q11EdgeS004G026082P07AtanShifted
    q11EdgeS004G026082P07AtanIndex_exact q11EdgeS004G026082P07AtanRatio_exact q11EdgeS004G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G026082P07AtanSeries.lo = N3.frac (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be3edb1054bf0d34
  have hBridge9 : q11EdgeS004G026082P07AtanSeries.hi = N3.frac (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf6f85e19a27cf03
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1632631642751681847741490923625973399144297228482518909266650173722085028808096768759685332299820471802703700480041126280324295139944292057142708421399279663979 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G026082P07AtanSeries.lo) = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1632631642774706628813270379106598295989656565608006440798855245495631272558015820379333565729060125327402736395898634188996271397017818962752441364243603686549 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G026082P07AtanSeries.hi) = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G026082P07AtanShifted.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7068dee3ea34623
  have hBridge21 : q11EdgeS004G026082P07AtanShifted.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03234dc47077362f
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G026082P07AtanSeries.lo) = q11EdgeS004G026082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G026082P07AtanSeries.hi) = q11EdgeS004G026082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G026082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ce7c36d73c6442d : q11EdgeS004G026082P07AtanPositive.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2998d6939088ac80 : q11EdgeS004G026082P07AtanPositive.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G026082P07AtanPositive_exact : atanP q11EdgeS004G026082P07AtanMagnitude = q11EdgeS004G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G026082P07AtanMagnitude q11EdgeS004G026082P07AtanReduced q11EdgeS004G026082P07AtanShifted q11EdgeS004G026082P07AtanPositive
    q11EdgeS004G026082P07AtanReduced_exact q11EdgeS004G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07AtanMagnitude = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hInt5 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (639029432042467911707 : Int) * 1 ≤ (1 : Int) * 644965886393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5936454351282088293 rfl
  have hBridge8 : q11EdgeS004G026082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P07AtanShifted.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7068dee3ea34623
  have hBridge10 : q11EdgeS004G026082P07AtanShifted.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03234dc47077362f
  have hBridge11 : q11EdgeS004G026082P07AtanPositive.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ce7c36d73c6442d
  have hBridge12 : q11EdgeS004G026082P07AtanPositive.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2998d6939088ac80
  have hInt13 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G026082P07AtanShifted.lo = q11EdgeS004G026082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt19 : (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G026082P07AtanShifted.hi = q11EdgeS004G026082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G026082P07AtanValue_exact : atanI q11EdgeS004G026082P07AtanArgument = q11EdgeS004G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G026082P07AtanArgument q11EdgeS004G026082P07AtanMagnitude q11EdgeS004G026082P07AtanPositive q11EdgeS004G026082P07AtanValue
    q11EdgeS004G026082P07AtanMagnitude_exact q11EdgeS004G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07AtanArgument = N3.frac (639029432042467911707) (644965886393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (644965886393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644965886393749999999 rfl
  have hInt7 : (0 : Int) * 644965886393750000000 ≤ (639029432042467911707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639029432042467911707 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G026082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G026082P07AtanPositive.lo = N3.frac (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ce7c36d73c6442d
  have hBridge10 : q11EdgeS004G026082P07AtanPositive.hi = N3.frac (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2998d6939088ac80
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (858470941220 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 709974398579985591872312870335723464452854397895431143013903952445445797681801946497795827817034067979070365969643419105388510429124864632664273125760828503983030003950419968 rfl
  have hInt13 : (885578049877652574323689601082510990585498669285105406055316204838841032795787147675715651668091956486923200116225512611886469535076047390851944832138759354274622918186635643 : Int) * 1099511627776 < ((858470941220 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 424255447056027566087257359615039641790212071058490806542056506599864562772417786769257259173891722473711870080556145499305268964024424060314061683957955496016969996049580031 rfl
  have hBridge14 : (rdn q11EdgeS004G026082P07AtanPositive.lo) = N3.frac (858470941220) 1099511627776 := root129_rdn_cert (858470941220 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((858470941223 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 855837992267279610805719631201229754866797017657613819097076933681866468613790458955665984919102193712124660755564983897325998628642751624883614009152452912118853424593764351 rfl
  have hInt17 : (885578049879848388559727114570021784097515488310135165012332612655827547876400756947975095618218231800777548345948820977247696772449329584241746504793276824441333247625260677 : Int) * 1099511627776 ≤ (858470941223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 278391853368733547153850598749533351376269451296308130458883525363443891840429274311387102071823596740657575294634580707367780764506537068094720800566331087881146575406235648 rfl
  have hBridge18 : (rup q11EdgeS004G026082P07AtanPositive.hi) = N3.frac (858470941223) 1099511627776 := root129_rup_cert (858470941223 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G026082P07AtanValue.lo = N3.frac (214617735305) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G026082P07AtanValue.hi = N3.frac (858470941223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858470941220 : Int) * 274877906944 = (214617735305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G026082P07AtanPositive.lo) = q11EdgeS004G026082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (858470941223 : Int) * 1099511627776 = (858470941223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G026082P07AtanPositive.hi) = q11EdgeS004G026082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G026082P07 : EV := ⟨⟨((-21893920803 : Rat) / 1099511627776), ((-5473480183 : Rat) / 274877906944)⟩, ⟨((414608104889 : Rat) / 2199023255552), ((207304052523 : Rat) / 1099511627776)⟩, ⟨((214617735305 : Rat) / 274877906944), ((858470941223 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G026082P07AtU_exact : edge q11EdgeS004G026082P07U q11EdgeS004G026082Y = q11EdgeS004G026082P07 := by
  refine q11Edge082_exact q11EdgeS004G026082P07U q11EdgeS004G026082Y q11EdgeS004G026082P07LogArgument q11EdgeS004G026082P07AtanArgument q11EdgeS004G026082P07LogValue q11EdgeS004G026082P07AtanValue q11EdgeS004G026082P07
    q11EdgeS004G026082P07LogArgument_exact q11EdgeS004G026082P07AtanArgument_exact q11EdgeS004G026082P07LogValue_exact q11EdgeS004G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G026082P07U = N3.frac (639029432042467911707) (751917791685643105625) := rfl
  have hBridge5 : q11EdgeS004G026082Y = N3.frac (1031945418230000000) (1203068466697028969) := rfl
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
  have hInt17 : 0 < (751917791685643105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751917791685643105624 rfl
  have hInt18 : (0 : Int) * 751917791685643105625 ≤ (639029432042467911707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639029432042467911707 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G026082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1203068466697028969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203068466697028968 rfl
  have hInt22 : (0 : Int) * 1203068466697028969 ≤ (1031945418230000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031945418230000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G026082P07LogValue.lo = N3.frac (414608104889) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G026082P07LogValue.hi = N3.frac (207304052523) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (414608104889 : Int) * (2199023255552 : Int) = (414608104889 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) = N3.frac (414608104889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (207304052523 : Int) * (1099511627776 : Int) = (207304052523 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) = N3.frac (207304052523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G026082P07AtanValue.lo = N3.frac (214617735305) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G026082P07AtanValue.hi = N3.frac (858470941223) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((414608104889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1784415150663 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1784415150663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (639029432042467911707 : Int) * (-1784415150663 : Int) * (1653484710180033459910271303680000 : Int) = (-1140293800256151698482989386511741 : Int) * 751917791685643105625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1140293800256151698482989386511741) (1653484710180033459910271303680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1031945418230000000 : Int) * (214617735305 : Int) * (2583569859656302281109798912 : Int) = (1730263973585106731329296875 : Int) * 1203068466697028969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.lo) = N3.frac (1730263973585106731329296875) (2583569859656302281109798912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2583569859656302281109798912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1653484710180033459910271303680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1140293800256151698482989386511741 : Int) * 2583569859656302281109798912 + (1730263973585106731329296875 : Int) * 1653484710180033459910271303680000) * (1653484710180033459910271303680000 : Int) = (-32924857161683390432239386511741 : Int) * 1653484710180033459910271303680000 * 2583569859656302281109798912 := rfl
  have hBridge57 : ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.lo)) = N3.frac (-32924857161683390432239386511741) (1653484710180033459910271303680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((207304052523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-892207575253 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-892207575253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (751917791685643105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (28508357072069542412246056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (639029432042467911707 : Int) * (-892207575253 : Int) * (28508357072069542412246056960000 : Int) = (-19660237933721104787108998696099 : Int) * 751917791685643105625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (-19660237933721104787108998696099) (28508357072069542412246056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1203068466697028969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1031945418230000000 : Int) * (858470941223 : Int) * (10334279438625209124439195648 : Int) = (6921055894364613146056953125 : Int) * 1203068466697028969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.hi) = N3.frac (6921055894364613146056953125) (10334279438625209124439195648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28508357072069542412246056960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10334279438625209124439195648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826742355090016729955135651840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19660237933721104787108998696099 : Int) * 10334279438625209124439195648 + (6921055894364613146056953125 : Int) * 28508357072069542412246056960000) * (826742355090016729955135651840000 : Int) = (-16462428528742987141604712186871 : Int) * 28508357072069542412246056960000 * 10334279438625209124439195648 := rfl
  have hBridge77 : ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.hi)) = N3.frac (-16462428528742987141604712186871) (826742355090016729955135651840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1653484710180033459910271303680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-21893920803 : Int) * 1653484710180033459910271303680000 ≤ (-32924857161683390432239386511741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1518264612671483316589517009321984 rfl
  have hInt80 : (-32924857161683390432239386511741 : Int) * 1099511627776 < ((-21893920803 : Int)+1) * 1653484710180033459910271303680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135220097508550143320754294358015 rfl
  have hBridge81 : (rdn ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.lo))) = N3.frac (-21893920803) 1099511627776 := root129_rdn_cert (-21893920803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (826742355090016729955135651840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-21893920732 : Int)-1) * 826742355090016729955135651840000 < (-16462428528742987141604712186871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170302770071172098308727692591103 rfl
  have hInt84 : (-16462428528742987141604712186871 : Int) * 1099511627776 ≤ (-21893920732 : Int) * 826742355090016729955135651840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656439585018844631646407959248896 rfl
  have hBridge85 : (rup ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.hi))) = N3.frac (-21893920732) 1099511627776 := root129_rup_cert (-21893920732 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G026082P07.g.lo = N3.frac (-21893920803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-21893920803 : Int) * 1099511627776 = (-21893920803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.lo))) = q11EdgeS004G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G026082P07.g.hi = N3.frac (-5473480183) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-21893920732 : Int) * 274877906944 = (-5473480183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G026082Y * q11EdgeS004G026082P07AtanValue.hi))) = q11EdgeS004G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G026082P07.l.lo = N3.frac (414608104889) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (414608104889 : Int) * 2199023255552 = (414608104889 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.lo) = q11EdgeS004G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G026082P07.l.hi = N3.frac (207304052523) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (207304052523 : Int) * 1099511627776 = (207304052523 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G026082P07LogValue.hi) = q11EdgeS004G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G026082P07.a.lo = N3.frac (214617735305) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214617735305 : Int) * 274877906944 = (214617735305 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G026082P07AtanValue.lo = q11EdgeS004G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G026082P07.a.hi = N3.frac (858470941223) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858470941223 : Int) * 1099511627776 = (858470941223 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G026082P07AtanValue.hi = q11EdgeS004G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G026082P07_exact : edge (q11EdgeS004G026082X - pinnedEdge 7) q11EdgeS004G026082Y = q11EdgeS004G026082P07 := by
  rw [q11EdgeS004G026082P07U_exact]
  exact q11EdgeS004G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
