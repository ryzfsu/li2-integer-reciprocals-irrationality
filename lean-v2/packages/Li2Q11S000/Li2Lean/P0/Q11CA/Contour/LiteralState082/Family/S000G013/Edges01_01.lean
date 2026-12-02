/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P01U : Rat := ((12695898048247665103 : Rat) / 6250670129002922500)
def q11EdgeS000G013082P01LogArgument : Rat := ((161207791148400283863594675891244000609 : Rat) / 39070877061609411807904013541006250000)
def q11EdgeS000G013082P01AtanArgument : Rat := ((12695898048247665103 : Rat) / 148202216250000000)
theorem q11EdgeS000G013082P01U_exact : q11EdgeS000G013082X - pinnedEdge 1 = q11EdgeS000G013082P01U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (12 : Int) * 12501340258005845000) * (6250670129002922500 : Int) = (12695898048247665103 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 1) = N3.frac (12695898048247665103) (6250670129002922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P01U = N3.frac (12695898048247665103) (6250670129002922500) := rfl
  have hInt9 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12695898048247665103 : Int) * 6250670129002922500 = (12695898048247665103 : Int) * 6250670129002922500 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 1) = q11EdgeS000G013082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P01LogArgument_exact : q11EdgeS000G013082P01U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P01LogArgument := by
  have hBridge1 : q11EdgeS000G013082P01U = N3.frac (12695898048247665103) (6250670129002922500) := rfl
  have hInt2 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12695898048247665103 : Int) * (12695898048247665103 : Int) * (39070877061609411807904013541006250000 : Int) = (161185827251498872099532175891244000609 : Int) * 6250670129002922500 * 6250670129002922500 := rfl
  have hBridge6 : (q11EdgeS000G013082P01U * q11EdgeS000G013082P01U) = N3.frac (161185827251498872099532175891244000609) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01U ^ 2) = (q11EdgeS000G013082P01U * q11EdgeS000G013082P01U) := pow_two q11EdgeS000G013082P01U
  have hBridge8 : (q11EdgeS000G013082P01U ^ 2) = N3.frac (161185827251498872099532175891244000609) (39070877061609411807904013541006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((161185827251498872099532175891244000609 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 39070877061609411807904013541006250000) * (39070877061609411807904013541006250000 : Int) = (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P01U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P01LogArgument = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := rfl
  have hInt23 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 = (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P01U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P01AtanArgument_exact : q11EdgeS000G013082P01U / q11EdgeS000G013082Y = q11EdgeS000G013082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P01U = N3.frac (12695898048247665103) (6250670129002922500) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12695898048247665103 : Int) * 2500268051601169 * (148202216250000000 : Int) = (12695898048247665103 : Int) * 6250670129002922500 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P01U / q11EdgeS000G013082Y) = N3.frac (12695898048247665103) (148202216250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P01AtanArgument = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hInt10 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12695898048247665103 : Int) * 148202216250000000 = (12695898048247665103 : Int) * 148202216250000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P01U / q11EdgeS000G013082Y) = q11EdgeS000G013082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P01LogK : Int := 2
def q11EdgeS000G013082P01LogDown : Rat := ((35442367457 : Rat) / 34359738368)
def q11EdgeS000G013082P01LogUp : Rat := ((1134155758625 : Rat) / 1099511627776)
def q11EdgeS000G013082P01LogY : Rat := ((1082629089 : Rat) / 69802105825)
theorem q11EdgeS000G013082P01LogK_exact : logRed q11EdgeS000G013082P01LogArgument = q11EdgeS000G013082P01LogK := by
  have hBridge1 : q11EdgeS000G013082P01LogArgument = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := rfl
  have hInt2 : (39070877061609411807904013541006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13480232442140689824370253174004613711 : Int) * 161207791148400283863594675891244000609 + (55619905658575223850948912354021329327 : Int) * 39070877061609411807904013541006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P01LogArgument.num = (161207791148400283863594675891244000609 : Int) ∧ q11EdgeS000G013082P01LogArgument.den = (39070877061609411807904013541006250000 : Nat) := N3.canonical hInt2 (-13480232442140689824370253174004613711) (55619905658575223850948912354021329327) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 161207791148400283863594675891244000609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (161207791148400283863594675891244000609 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 161207791148400283863594675891244000609 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39070877061609411807904013541006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39070877061609411807904013541006250000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39070877061609411807904013541006250000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161207791148400283863594675891244000609 : Int) * 1 * (156283508246437647231616054164025000000 : Int) = (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P01LogArgument / pow2z (2 : Int)) = N3.frac (161207791148400283863594675891244000609) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (161207791148400283863594675891244000609 : Int) * 3 ≤ (4 : Int) * 156283508246437647231616054164025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141510659540549737335680188982367998173 rfl
  have hBridge42 : (q11EdgeS000G013082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt45 : (2 : Int) * 156283508246437647231616054164025000000 ≤ (161207791148400283863594675891244000609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171056356952325557127551919345682001827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 161207791148400283863594675891244000609 : Int) - (Nat.log2 39070877061609411807904013541006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G013082P01LogDown_exact : rdn (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK) = q11EdgeS000G013082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogArgument = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := rfl
  have hInt10 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161207791148400283863594675891244000609 : Int) * 1 * (156283508246437647231616054164025000000 : Int) = (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK) = N3.frac (161207791148400283863594675891244000609) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (156283508246437647231616054164025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134155758624 : Int) * 156283508246437647231616054164025000000 ≤ (161207791148400283863594675891244000609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92390747794249087971586650894325315584 rfl
  have hInt18 : (161207791148400283863594675891244000609 : Int) * 1099511627776 < ((1134155758624 : Int)+1) * 156283508246437647231616054164025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63892760452188559260029403269699684415 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK)) = N3.frac (1134155758624) 1099511627776 := root129_rdn_cert (1134155758624 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P01LogDown = N3.frac (35442367457) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134155758624 : Int) * 34359738368 = (35442367457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK)) = q11EdgeS000G013082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P01LogUp_exact : rup (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK) = q11EdgeS000G013082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G013082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogArgument = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := rfl
  have hInt10 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161207791148400283863594675891244000609 : Int) * 1 * (156283508246437647231616054164025000000 : Int) = (161207791148400283863594675891244000609 : Int) * 39070877061609411807904013541006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK) = N3.frac (161207791148400283863594675891244000609) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (156283508246437647231616054164025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134155758625 : Int)-1) * 156283508246437647231616054164025000000 < (161207791148400283863594675891244000609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92390747794249087971586650894325315583 rfl
  have hInt18 : (161207791148400283863594675891244000609 : Int) * 1099511627776 ≤ (1134155758625 : Int) * 156283508246437647231616054164025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63892760452188559260029403269699684416 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK)) = N3.frac (1134155758625) 1099511627776 := root129_rup_cert (1134155758625 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P01LogUp = N3.frac (1134155758625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134155758625 : Int) * 1099511627776 = (1134155758625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P01LogArgument / pow2z q11EdgeS000G013082P01LogK)) = q11EdgeS000G013082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P01LogY_exact : logCoordinate q11EdgeS000G013082P01LogDown = q11EdgeS000G013082P01LogY := by
  have hBridge1 : q11EdgeS000G013082P01LogDown = N3.frac (35442367457) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35442367457 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (1082629089 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P01LogDown - (1 : Rat)) = N3.frac (1082629089) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35442367457 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (69802105825 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P01LogDown + (1 : Rat)) = N3.frac (69802105825) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082629089 : Int) * 34359738368 * (69802105825 : Int) = (1082629089 : Int) * 34359738368 * (69802105825 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P01LogDown - (1 : Rat)) / (q11EdgeS000G013082P01LogDown + (1 : Rat))) = N3.frac (1082629089) (69802105825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P01LogDown = ((q11EdgeS000G013082P01LogDown - (1 : Rat)) / (q11EdgeS000G013082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P01LogDown = N3.frac (1082629089) (69802105825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt23 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1082629089 : Int) * 69802105825 = (1082629089 : Int) * 69802105825 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P01LogDown = q11EdgeS000G013082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P01LogH0 : Rat := ((211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332 : Rat) / 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125)
def q11EdgeS000G013082P01LogH1 : Rat := ((43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701 : Rat) / 130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375)
def q11EdgeS000G013082P01LogH2 : Rat := ((1781584810888268631875039842829161889817160985428674046910825904352 : Rat) / 8906393399004983232812370058650563606101295806193211692093017578125)
def q11EdgeS000G013082P01LogH3 : Rat := ((261184890907469003239969466498832962629493687 : Rat) / 1827952155977584397287767674925011179342578125)
def q11EdgeS000G013082P01LogH4 : Rat := ((53606222525348628966164 : Rat) / 482361063782845394131875)
def q11EdgeS000G013082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P01LogP1 : Rat := ((1172085744348969921 : Rat) / 4872333977604498930625)
def q11EdgeS000G013082P01LogP2 : Rat := ((1373784992106078875099592453762746241 : Rat) / 23739638389319277886854125648376768562890625)
def q11EdgeS000G013082P01LogP3 : Rat := ((1610193805048097225410032863928567673087470012464816961 : Rat) / 115667446740324457568991818943513813066250594885626125871337890625)
def q11EdgeS000G013082P01LogP4 : Rat := ((1887285204535899197171377964333824365097632077158002497897220174159630081 : Rat) / 563570430855641598480143937739503336882247042736163238888429422212482666845855712890625)
def q11EdgeS000G013082P01LogP5 : Rat := ((2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601 : Rat) / 2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625)
def q11EdgeS000G013082P01LogP6 : Rat := ((2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521 : Rat) / 13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625)
theorem q11EdgeS000G013082P01LogH6_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 6 0 = q11EdgeS000G013082P01LogH6 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P01LogH5_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 5 1 = q11EdgeS000G013082P01LogH5 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4872333977604498930625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH6)) = q11EdgeS000G013082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 5 0 q11EdgeS000G013082P01LogH6 q11EdgeS000G013082P01LogH5 q11EdgeS000G013082P01LogH6_exact hBridge32
theorem q11EdgeS000G013082P01LogH4_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 4 2 = q11EdgeS000G013082P01LogH4 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH4 = N3.frac (53606222525348628966164) (482361063782845394131875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53595673753649488236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (1 : Int) * (53595673753649488236875 : Int) = (1172085744348969921 : Int) * 4872333977604498930625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH5) = N3.frac (1172085744348969921) (53595673753649488236875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53595673753649488236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482361063782845394131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53595673753649488236875 + (1172085744348969921 : Int) * 9) * (482361063782845394131875 : Int) = (53606222525348628966164 : Int) * 9 * 53595673753649488236875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH5)) = N3.frac (53606222525348628966164) (482361063782845394131875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482361063782845394131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482361063782845394131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53606222525348628966164 : Int) * 482361063782845394131875 = (53606222525348628966164 : Int) * 482361063782845394131875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH5)) = q11EdgeS000G013082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 4 1 q11EdgeS000G013082P01LogH5 q11EdgeS000G013082P01LogH4 q11EdgeS000G013082P01LogH5_exact hBridge32
theorem q11EdgeS000G013082P01LogH3_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 3 3 = q11EdgeS000G013082P01LogH3 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH3 = N3.frac (261184890907469003239969466498832962629493687) (1827952155977584397287767674925011179342578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH4 = N3.frac (53606222525348628966164) (482361063782845394131875) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482361063782845394131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261136022282512056755395382132144454191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (53606222525348628966164 : Int) * (261136022282512056755395382132144454191796875 : Int) = (6981232136706640653440623812644062528116 : Int) * 4872333977604498930625 * 482361063782845394131875 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH4) = N3.frac (6981232136706640653440623812644062528116) (261136022282512056755395382132144454191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261136022282512056755395382132144454191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1827952155977584397287767674925011179342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261136022282512056755395382132144454191796875 + (6981232136706640653440623812644062528116 : Int) * 7) * (1827952155977584397287767674925011179342578125 : Int) = (261184890907469003239969466498832962629493687 : Int) * 7 * 261136022282512056755395382132144454191796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH4)) = N3.frac (261184890907469003239969466498832962629493687) (1827952155977584397287767674925011179342578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1827952155977584397287767674925011179342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1827952155977584397287767674925011179342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261184890907469003239969466498832962629493687 : Int) * 1827952155977584397287767674925011179342578125 = (261184890907469003239969466498832962629493687 : Int) * 1827952155977584397287767674925011179342578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH4)) = q11EdgeS000G013082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 3 2 q11EdgeS000G013082P01LogH4 q11EdgeS000G013082P01LogH3 q11EdgeS000G013082P01LogH4_exact hBridge32
theorem q11EdgeS000G013082P01LogH2_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 2 4 = q11EdgeS000G013082P01LogH2 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH2 = N3.frac (1781584810888268631875039842829161889817160985428674046910825904352) (8906393399004983232812370058650563606101295806193211692093017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH3 = N3.frac (261184890907469003239969466498832962629493687) (1827952155977584397287767674925011179342578125) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1827952155977584397287767674925011179342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (261184890907469003239969466498832962629493687 : Int) * (8906393399004983232812370058650563606101295806193211692093017578125 : Int) = (306131087271985312565831099049168596901824190031708492222388727 : Int) * 4872333977604498930625 * 1827952155977584397287767674925011179342578125 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH3) = N3.frac (306131087271985312565831099049168596901824190031708492222388727) (8906393399004983232812370058650563606101295806193211692093017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8906393399004983232812370058650563606101295806193211692093017578125 + (306131087271985312565831099049168596901824190031708492222388727 : Int) * 5) * (8906393399004983232812370058650563606101295806193211692093017578125 : Int) = (1781584810888268631875039842829161889817160985428674046910825904352 : Int) * 5 * 8906393399004983232812370058650563606101295806193211692093017578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH3)) = N3.frac (1781584810888268631875039842829161889817160985428674046910825904352) (8906393399004983232812370058650563606101295806193211692093017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1781584810888268631875039842829161889817160985428674046910825904352 : Int) * 8906393399004983232812370058650563606101295806193211692093017578125 = (1781584810888268631875039842829161889817160985428674046910825904352 : Int) * 8906393399004983232812370058650563606101295806193211692093017578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH3)) = q11EdgeS000G013082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 2 3 q11EdgeS000G013082P01LogH3 q11EdgeS000G013082P01LogH2 q11EdgeS000G013082P01LogH3_exact hBridge32
theorem q11EdgeS000G013082P01LogH1_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 1 5 = q11EdgeS000G013082P01LogH1 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH1 = N3.frac (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701) (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH2 = N3.frac (1781584810888268631875039842829161889817160985428674046910825904352) (8906393399004983232812370058650563606101295806193211692093017578125) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8906393399004983232812370058650563606101295806193211692093017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (1781584810888268631875039842829161889817160985428674046910825904352 : Int) * (43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125 : Int) = (2088170159190795150973597233504272014346738198759645952736292815042107967774470996192 : Int) * 4872333977604498930625 * 8906393399004983232812370058650563606101295806193211692093017578125 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH2) = N3.frac (2088170159190795150973597233504272014346738198759645952736292815042107967774470996192) (43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125 + (2088170159190795150973597233504272014346738198759645952736292815042107967774470996192 : Int) * 3) * (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 : Int) = (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701 : Int) * 3 * 43394923175884403082971083205941756939933022290684569394409065510361165347130889892578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH2)) = N3.frac (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701) (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701 : Int) * 130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 = (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701 : Int) * 130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH2)) = q11EdgeS000G013082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 1 4 q11EdgeS000G013082P01LogH2 q11EdgeS000G013082P01LogH1 q11EdgeS000G013082P01LogH2_exact hBridge32
theorem q11EdgeS000G013082P01LogH0_exact : hsum (q11EdgeS000G013082P01LogY ^ 2) 0 6 = q11EdgeS000G013082P01LogH0 := by
  have hBridge1 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt2 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge6 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge8 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P01LogH0 = N3.frac (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332) (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P01LogH1 = N3.frac (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701) (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375) := rfl
  have hInt19 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1172085744348969921 : Int) * (43401187686361975468424003997642269755976062505280848332267274388806291671034213305566701 : Int) * (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) = (16956637791666307902811136196551792220780936243565420952278522411393486713157398013484537829583768169400207 : Int) * 4872333977604498930625 * 130184769527653209248913249617825270819799066872053708183227196531083496041392669677734375 := rfl
  have hBridge23 : ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH1) = N3.frac (16956637791666307902811136196551792220780936243565420952278522411393486713157398013484537829583768169400207) (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 + (16956637791666307902811136196551792220780936243565420952278522411393486713157398013484537829583768169400207 : Int) * 1) * (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) = (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332 : Int) * 1 * 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH1)) = N3.frac (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332) (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332 : Int) * 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 = (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332 : Int) * 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P01LogY ^ 2) * q11EdgeS000G013082P01LogH1)) = q11EdgeS000G013082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 0 5 q11EdgeS000G013082P01LogH1 q11EdgeS000G013082P01LogH0 q11EdgeS000G013082P01LogH1_exact hBridge32
theorem q11EdgeS000G013082P01LogP0_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P01LogP0 := by
  have hBridge1 : q11EdgeS000G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P01LogP1_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P01LogP1 := by
  have hBridge1 : q11EdgeS000G013082P01LogP1 = N3.frac (1172085744348969921) (4872333977604498930625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1172085744348969921 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 1 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP0 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1172085744348969921 : Int) * 4872333977604498930625 = (1172085744348969921 : Int) * 4872333977604498930625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP0 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 0 q11EdgeS000G013082P01LogP0 q11EdgeS000G013082P01LogP1 q11EdgeS000G013082P01LogP0_exact hBridge19
theorem q11EdgeS000G013082P01LogP2_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P01LogP2 := by
  have hBridge1 : q11EdgeS000G013082P01LogP2 = N3.frac (1373784992106078875099592453762746241) (23739638389319277886854125648376768562890625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP1 = N3.frac (1172085744348969921) (4872333977604498930625) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23739638389319277886854125648376768562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1172085744348969921 : Int) * (1172085744348969921 : Int) * (23739638389319277886854125648376768562890625 : Int) = (1373784992106078875099592453762746241 : Int) * 4872333977604498930625 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP1 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (1373784992106078875099592453762746241) (23739638389319277886854125648376768562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23739638389319277886854125648376768562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23739638389319277886854125648376768562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1373784992106078875099592453762746241 : Int) * 23739638389319277886854125648376768562890625 = (1373784992106078875099592453762746241 : Int) * 23739638389319277886854125648376768562890625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP1 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 1 q11EdgeS000G013082P01LogP1 q11EdgeS000G013082P01LogP2 q11EdgeS000G013082P01LogP1_exact hBridge19
theorem q11EdgeS000G013082P01LogP3_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P01LogP3 := by
  have hBridge1 : q11EdgeS000G013082P01LogP3 = N3.frac (1610193805048097225410032863928567673087470012464816961) (115667446740324457568991818943513813066250594885626125871337890625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP2 = N3.frac (1373784992106078875099592453762746241) (23739638389319277886854125648376768562890625) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (23739638389319277886854125648376768562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115667446740324457568991818943513813066250594885626125871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1373784992106078875099592453762746241 : Int) * (1172085744348969921 : Int) * (115667446740324457568991818943513813066250594885626125871337890625 : Int) = (1610193805048097225410032863928567673087470012464816961 : Int) * 23739638389319277886854125648376768562890625 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP2 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (1610193805048097225410032863928567673087470012464816961) (115667446740324457568991818943513813066250594885626125871337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115667446740324457568991818943513813066250594885626125871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115667446740324457568991818943513813066250594885626125871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610193805048097225410032863928567673087470012464816961 : Int) * 115667446740324457568991818943513813066250594885626125871337890625 = (1610193805048097225410032863928567673087470012464816961 : Int) * 115667446740324457568991818943513813066250594885626125871337890625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP2 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 2 q11EdgeS000G013082P01LogP2 q11EdgeS000G013082P01LogP3 q11EdgeS000G013082P01LogP2_exact hBridge19
theorem q11EdgeS000G013082P01LogP4_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P01LogP4 := by
  have hBridge1 : q11EdgeS000G013082P01LogP4 = N3.frac (1887285204535899197171377964333824365097632077158002497897220174159630081) (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP3 = N3.frac (1610193805048097225410032863928567673087470012464816961) (115667446740324457568991818943513813066250594885626125871337890625) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (115667446740324457568991818943513813066250594885626125871337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1610193805048097225410032863928567673087470012464816961 : Int) * (1172085744348969921 : Int) * (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 : Int) = (1887285204535899197171377964333824365097632077158002497897220174159630081 : Int) * 115667446740324457568991818943513813066250594885626125871337890625 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP3 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (1887285204535899197171377964333824365097632077158002497897220174159630081) (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1887285204535899197171377964333824365097632077158002497897220174159630081 : Int) * 563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 = (1887285204535899197171377964333824365097632077158002497897220174159630081 : Int) * 563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP3 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 3 q11EdgeS000G013082P01LogP3 q11EdgeS000G013082P01LogP4 q11EdgeS000G013082P01LogP3_exact hBridge19
theorem q11EdgeS000G013082P01LogP5_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P01LogP5 := by
  have hBridge1 : q11EdgeS000G013082P01LogP5 = N3.frac (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601) (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP4 = N3.frac (1887285204535899197171377964333824365097632077158002497897220174159630081) (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1887285204535899197171377964333824365097632077158002497897220174159630081 : Int) * (1172085744348969921 : Int) * (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 : Int) = (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601 : Int) * 563570430855641598480143937739503336882247042736163238888429422212482666845855712890625 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP4 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601) (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601 : Int) * 2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 = (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601 : Int) * 2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP4 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 4 q11EdgeS000G013082P01LogP4 q11EdgeS000G013082P01LogP5 q11EdgeS000G013082P01LogP4_exact hBridge19
theorem q11EdgeS000G013082P01LogP6_exact : (q11EdgeS000G013082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P01LogP6 := by
  have hBridge1 : q11EdgeS000G013082P01LogP6 = N3.frac (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521) (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625) := rfl
  have hBridge2 : q11EdgeS000G013082P01LogP5 = N3.frac (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601) (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625) := rfl
  have hBridge3 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hInt4 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge8 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge10 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge9.trans hBridge8
  have hInt11 : (2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2212060083757257353956978821332275187005501232109998586554615779570695188549757614755793601 : Int) * (1172085744348969921 : Int) * (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 : Int) = (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521 : Int) * 2745903359031149465193502717728267319055855861395116654335541737935849810609866605191216992421054840087890625 * 4872333977604498930625 := rfl
  have hBridge15 : (q11EdgeS000G013082P01LogP5 * (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521) (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521 : Int) * 13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 = (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521 : Int) * 13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 := rfl
  have hBridge19 : (q11EdgeS000G013082P01LogP5 * (q11EdgeS000G013082P01LogY ^ 2)) = q11EdgeS000G013082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01LogY ^ 2) 5 q11EdgeS000G013082P01LogP5 q11EdgeS000G013082P01LogP6 q11EdgeS000G013082P01LogP5_exact hBridge19
def q11EdgeS000G013082P01LogPositive : QI := ⟨((1558356306029 : Rat) / 1099511627776), ((1558356306031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P01LogPositive_exact : logPos q11EdgeS000G013082P01LogArgument q11EdgeS000G013082P01LogK = q11EdgeS000G013082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P01LogArgument q11EdgeS000G013082P01LogK q11EdgeS000G013082P01LogDown q11EdgeS000G013082P01LogUp q11EdgeS000G013082P01LogY q11EdgeS000G013082P01LogH0 q11EdgeS000G013082P01LogP6 q11EdgeS000G013082P01LogPositive
    q11EdgeS000G013082P01LogDown_exact q11EdgeS000G013082P01LogUp_exact q11EdgeS000G013082P01LogY_exact q11EdgeS000G013082P01LogH0_exact q11EdgeS000G013082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01LogDown = N3.frac (35442367457) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G013082P01LogUp = N3.frac (1134155758625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P01LogY = N3.frac (1082629089) (69802105825) := rfl
  have hBridge7 : q11EdgeS000G013082P01LogH0 = N3.frac (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332) (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125) := rfl
  have hBridge8 : q11EdgeS000G013082P01LogP6 = N3.frac (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521) (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35442367457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35442367456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (69802105825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69802105824 rfl
  have hInt15 : (0 : Int) * 69802105825 ≤ (1082629089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082629089 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1082629089 : Int) * (211451515283190175127802520401273135359521682263667547804788992343471828903672885997737192954250806454936978332 : Int) * (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) = (228923561358709756312363301233934248974452646344861855078762656618040881223147245321731073269477769269823740403985899548 : Int) * 69802105825 * 211434558645398508819899709265076583567300901327423982383836713821060435416959728599723708416421222686767578125 := rfl
  have hBridge21 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0) = N3.frac (228923561358709756312363301233934248974452646344861855078762656618040881223147245321731073269477769269823740403985899548) (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (228923561358709756312363301233934248974452646344861855078762656618040881223147245321731073269477769269823740403985899548 : Int) * (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) = (457847122717419512624726602467868497948905292689723710157525313236081762446294490643462146538955538539647480807971799096 : Int) * 1 * 14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) = N3.frac (457847122717419512624726602467868497948905292689723710157525313236081762446294490643462146538955538539647480807971799096) (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (933879458577446605461083986250457009018552815057736484480761035313235588506350918998056216273671946226348583452652683040966093540191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1082629089 : Int) * (2592724089815269733788160347780518770453079230490134374695644102692334201450701848773998740529001871233275521 : Int) * (933879458577446605461083986250457009018552815057736484480761035313235588506350918998056216273671946226348583452652683040966093540191650390625 : Int) = (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 69802105825 * 13378958235425794984761607459003290163539314897993430049655110606589433629115743357275084276064846733101387539014875888824462890625 := rfl
  have hBridge31 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) = N3.frac (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369) (933879458577446605461083986250457009018552815057736484480761035313235588506350918998056216273671946226348583452652683040966093540191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (69802105825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1082629089 : Int) * (1082629089 : Int) * (4872333977604498930625 : Int) = (1172085744348969921 : Int) * 69802105825 * 69802105825 := rfl
  have hBridge36 : (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) = N3.frac (1172085744348969921) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082P01LogY ^ 2) = (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogY) := pow_two q11EdgeS000G013082P01LogY
  have hBridge38 : (q11EdgeS000G013082P01LogY ^ 2) = N3.frac (1172085744348969921) (4872333977604498930625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4872333977604498930625 - (1172085744348969921 : Int) * 1) * (4872333977604498930625 : Int) = (4871161891860149960704 : Int) * 1 * 4872333977604498930625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2)) = N3.frac (4871161891860149960704) (4872333977604498930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (933879458577446605461083986250457009018552815057736484480761035313235588506350918998056216273671946226348583452652683040966093540191650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4872333977604498930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (933654805094050313898414865065409777311935728215964611542181121666315555379351078619701669844404262621897674309949521920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4871161891860149960704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 4872333977604498930625 * (933654805094050313898414865065409777311935728215964611542181121666315555379351078619701669844404262621897674309949521920000000000000000000000 : Int) = (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 933879458577446605461083986250457009018552815057736484480761035313235588506350918998056216273671946226348583452652683040966093540191650390625 * (4871161891860149960704 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))) = N3.frac (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369) (933654805094050313898414865065409777311935728215964611542181121666315555379351078619701669844404262621897674309949521920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (933654805094050313898414865065409777311935728215964611542181121666315555379351078619701669844404262621897674309949521920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * (466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 : Int) = (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 1 * 933654805094050313898414865065409777311935728215964611542181121666315555379351078619701669844404262621897674309949521920000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2)))) = N3.frac (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369) (466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G013082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G013082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G013082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G013082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134155758625 : Int) * 34359738368 - (35442367457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134155758624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35442367457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1134155758624 : Int) = (1 : Int) * 1099511627776 * (35442367457 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) / q11EdgeS000G013082P01LogDown) = N3.frac (1) (1134155758624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((457847122717419512624726602467868497948905292689723710157525313236081762446294490643462146538955538539647480807971799096 : Int) * 466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 - (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125) * (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Int) = (159303389748493676883625514150274549930962276512435905016375451128445078322668912088244041273467014961520041458745125827024812209661535946197 : Int) * 14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 * 466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) = N3.frac (159303389748493676883625514150274549930962276512435905016375451128445078322668912088244041273467014961520041458745125827024812209661535946197) (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((159303389748493676883625514150274549930962276512435905016375451128445078322668912088244041273467014961520041458745125827024812209661535946197 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000) * (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Int) = (7278065543187542301306062425059889637874835809117119317683377441883320883440823295331253918941002395267167366498619083633354000954263399073237 : Int) * 5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogK : Rat) * L2.lo)) = N3.frac (7278065543187542301306062425059889637874835809117119317683377441883320883440823295331253918941002395267167366498619083633354000954263399073237) (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((457847122717419512624726602467868497948905292689723710157525313236081762446294490643462146538955538539647480807971799096 : Int) * 466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 + (2806958519385059650180348556303546208403017284550355201564329827166024223800115820948810023346060673932576383786230369 : Int) * 14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125) * (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) = (31860677949698735376737453447540204248653248836134916606592063501741037227420665468888338761278123501916183055851747832370265778020966602863 : Int) * 14758577437628275361943835372007608662894193524074731792999506067657900626695200975481193360644477353757641315460205078125 * 466827402547025156949207432532704888655967864107982305771090560833157777689675539309850834922202131310948837154974760960000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) = N3.frac (31860677949698735376737453447540204248653248836134916606592063501741037227420665468888338761278123501916183055851747832370265778020966602863) (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134155758624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((31860677949698735376737453447540204248653248836134916606592063501741037227420665468888338761278123501916183055851747832370265778020966602863 : Int) * 1134155758624 + (1 : Int) * 1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000) * (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) = (31860677950604272625738838054460651904532972737139157319366291526182527517488440418997964371990109549730759680386057720370265778020966602863 : Int) * 1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 * 1134155758624 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) / q11EdgeS000G013082P01LogDown)) = N3.frac (31860677950604272625738838054460651904532972737139157319366291526182527517488440418997964371990109549730759680386057720370265778020966602863) (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31860677950604272625738838054460651904532972737139157319366291526182527517488440418997964371990109549730759680386057720370265778020966602863 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000) * (205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000 : Int) = (291122621727682799502456052161518116036776838392243948272570589655846562137302423107053166825466351596764713672403707731880855682084645635299 : Int) * 1027020285603455345288256351571950755043129301037561072696399233832947110917286186481671836828844688884087441740944474112000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) / q11EdgeS000G013082P01LogDown)) + ((q11EdgeS000G013082P01LogK : Rat) * L2.hi)) = N3.frac (291122621727682799502456052161518116036776838392243948272570589655846562137302423107053166825466351596764713672403707731880855682084645635299) (205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558356306029 : Int) * 5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 ≤ (7278065543187542301306062425059889637874835809117119317683377441883320883440823295331253918941002395267167366498619083633354000954263399073237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1306058344576356604359739834133801123565931280827589275842690398604788584214578777992467303506830197288961108004837849424407242073503707430912 rfl
  have hInt114 : (7278065543187542301306062425059889637874835809117119317683377441883320883440823295331253918941002395267167366498619083633354000954263399073237 : Int) * 1099511627776 < ((1558356306029 : Int)+1) * 5135101428017276726441281757859753775215646505187805363481996169164735554586430932408359184144223444420437208704722370560000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3829043083440920122081541923725952651649715224360216087639305770559946970371852154415891880637393247131476100699884521135592757926496292569087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogK : Rat) * L2.lo))) = N3.frac (1558356306029) 1099511627776 := root129_rdn_cert (1558356306029 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558356306031 : Int)-1) * 205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000 < (291122621727682799502456052161518116036776838392243948272570589655846562137302423107053166825466351596764713672403707731880855682084645635299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45968024049030106943514552893277281801130432922232020757269595394359552440333774987526990076485393436950922794619702028627483483737134465023 rfl
  have hInt118 : (291122621727682799502456052161518116036776838392243948272570589655846562137302423107053166825466351596764713672403707731880855682084645635299 : Int) * 1099511627776 ≤ (1558356306031 : Int) * 205404057120691069057651270314390151008625860207512214539279846766589422183457237296334367365768937776817488348188894822400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159436033071660962114136717421112869207495427285280193782010251372229869743123462308807377289283544339866565553569192793772516516262865534976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) / q11EdgeS000G013082P01LogDown)) + ((q11EdgeS000G013082P01LogK : Rat) * L2.hi))) = N3.frac (1558356306031) 1099511627776 := root129_rup_cert (1558356306031 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082P01LogPositive.lo = N3.frac (1558356306029) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G013082P01LogPositive.hi = N3.frac (1558356306031) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558356306029 : Int) * 1099511627776 = (1558356306029 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogK : Rat) * L2.lo))) = q11EdgeS000G013082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558356306031 : Int) * 1099511627776 = (1558356306031 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P01LogY * q11EdgeS000G013082P01LogP6) / ((1 : Rat) - (q11EdgeS000G013082P01LogY ^ 2))))) + ((q11EdgeS000G013082P01LogUp - q11EdgeS000G013082P01LogDown) / q11EdgeS000G013082P01LogDown)) + ((q11EdgeS000G013082P01LogK : Rat) * L2.hi))) = q11EdgeS000G013082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082P01LogValue : QI := ⟨((1558356306029 : Rat) / 1099511627776), ((1558356306031 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P01LogValue_exact : logI q11EdgeS000G013082P01LogArgument = q11EdgeS000G013082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P01LogArgument q11EdgeS000G013082P01LogK q11EdgeS000G013082P01LogPositive q11EdgeS000G013082P01LogValue q11EdgeS000G013082P01LogK_exact q11EdgeS000G013082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01LogArgument = N3.frac (161207791148400283863594675891244000609) (39070877061609411807904013541006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt7 : (0 : Int) * 39070877061609411807904013541006250000 < (161207791148400283863594675891244000609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161207791148400283863594675891244000608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P01LogPositive.lo = N3.frac (1558356306029) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P01LogPositive.hi = N3.frac (1558356306031) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082P01LogValue.lo = N3.frac (1558356306029) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P01LogValue.hi = N3.frac (1558356306031) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558356306029 : Int) * 1099511627776 = (1558356306029 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P01LogPositive.lo = q11EdgeS000G013082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558356306031 : Int) * 1099511627776 = (1558356306031 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082P01LogPositive.hi = q11EdgeS000G013082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P01AtanMagnitude : Rat := ((12695898048247665103 : Rat) / 148202216250000000)
def q11EdgeS000G013082P01AtanReduced : Rat := ((148202216250000000 : Rat) / 12695898048247665103)
def q11EdgeS000G013082P01AtanRatio : Rat := ((148202216250000000 : Rat) / 12695898048247665103)
def q11EdgeS000G013082P01AtanDown : Rat := ((12834858897 : Rat) / 1099511627776)
def q11EdgeS000G013082P01AtanUp : Rat := ((6417429449 : Rat) / 549755813888)
def q11EdgeS000G013082P01AtanIndex : Nat := 0
theorem q11EdgeS000G013082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P01AtanArgument = q11EdgeS000G013082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P01AtanArgument = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt5 : (0 : Int) * 148202216250000000 ≤ (12695898048247665103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12695898048247665103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P01AtanMagnitude = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hInt8 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12695898048247665103 : Int) * 148202216250000000 = (12695898048247665103 : Int) * 148202216250000000 := rfl
  have hBridge11 : q11EdgeS000G013082P01AtanArgument = q11EdgeS000G013082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P01AtanMagnitude = q11EdgeS000G013082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P01AtanMagnitude = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt5 : (1 : Int) * 148202216250000000 < (12695898048247665103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12547695831997665102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 148202216250000000 * (12695898048247665103 : Int) = (148202216250000000 : Int) * 1 * (12695898048247665103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P01AtanMagnitude) = N3.frac (148202216250000000) (12695898048247665103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P01AtanReduced = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hInt14 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148202216250000000 : Int) * 12695898048247665103 = (148202216250000000 : Int) * 12695898048247665103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P01AtanMagnitude) = q11EdgeS000G013082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P01AtanIndex_exact : atIdx q11EdgeS000G013082P01AtanReduced = q11EdgeS000G013082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P01AtanReduced = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12695898048247665103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12695898048247665102 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (148202216250000000 : Int) * 8 < (1 : Int) * 12695898048247665103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11510280318247665102 rfl
  have hBridge13 : q11EdgeS000G013082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P01AtanIndex]
theorem q11EdgeS000G013082P01AtanRatio_exact : (q11EdgeS000G013082P01AtanReduced - (q11EdgeS000G013082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P01AtanReduced * ((q11EdgeS000G013082P01AtanIndex : Rat) / 4)) = q11EdgeS000G013082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P01AtanReduced = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((148202216250000000 : Int) * 1 - (0 : Int) * 12695898048247665103) * (12695898048247665103 : Int) = (148202216250000000 : Int) * 12695898048247665103 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P01AtanReduced - ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (148202216250000000) (12695898048247665103) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148202216250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12695898048247665103 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P01AtanReduced * ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P01AtanReduced * ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (148202216250000000 : Int) * 1 * (12695898048247665103 : Int) = (148202216250000000 : Int) * 12695898048247665103 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P01AtanReduced - ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P01AtanReduced * ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (148202216250000000) (12695898048247665103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P01AtanRatio = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hInt35 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12695898048247665103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (148202216250000000 : Int) * 12695898048247665103 = (148202216250000000 : Int) * 12695898048247665103 := rfl
  have hBridge38 : ((q11EdgeS000G013082P01AtanReduced - ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P01AtanReduced * ((q11EdgeS000G013082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P01AtanDown_exact : rdn q11EdgeS000G013082P01AtanRatio = q11EdgeS000G013082P01AtanDown := by
  have hBridge1 : q11EdgeS000G013082P01AtanRatio = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hInt2 : 0 < (12695898048247665103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12834858897 : Int) * 12695898048247665103 ≤ (148202216250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9091778853284028609 rfl
  have hInt4 : (148202216250000000 : Int) * 1099511627776 < ((12834858897 : Int)+1) * 12695898048247665103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3604119194963636493 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P01AtanRatio) = N3.frac (12834858897) 1099511627776 := root129_rdn_cert (12834858897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12834858897 : Int) * 1099511627776 = (12834858897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P01AtanRatio) = q11EdgeS000G013082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P01AtanUp_exact : rup q11EdgeS000G013082P01AtanRatio = q11EdgeS000G013082P01AtanUp := by
  have hBridge1 : q11EdgeS000G013082P01AtanRatio = N3.frac (148202216250000000) (12695898048247665103) := rfl
  have hInt2 : 0 < (12695898048247665103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12834858898 : Int)-1) * 12695898048247665103 < (148202216250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9091778853284028608 rfl
  have hInt4 : (148202216250000000 : Int) * 1099511627776 ≤ (12834858898 : Int) * 12695898048247665103 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3604119194963636494 rfl
  have hBridge5 : (rup q11EdgeS000G013082P01AtanRatio) = N3.frac (12834858898) 1099511627776 := root129_rup_cert (12834858898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P01AtanUp = N3.frac (6417429449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12834858898 : Int) * 549755813888 = (6417429449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P01AtanRatio) = q11EdgeS000G013082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P01AtanH0 : Rat := ((142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371 : Rat) / (55 * 2 ^ 400))
def q11EdgeS000G013082P01AtanH1 : Rat := ((117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903 : Rat) / (165 * 2 ^ 320))
def q11EdgeS000G013082P01AtanH2 : Rat := ((19433426239644475279916349254552115905430338879166926973978052746944397851 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G013082P01AtanH3 : Rat := ((16074814355671701181586468966813229248232275844551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G013082P01AtanH4 : Rat := ((13296701413334767821258455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P01AtanP1 : Rat := ((164733602905900056609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082P01AtanP2 : Rat := ((27137159926358763575063863800189404578881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082P01AtanP3 : Rat := ((4470402127302688581482557857736210335896207732292301705874529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082P01AtanP4 : Rat := ((736425448868771974500391866521236566931162909758268066311475354910101088951212161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082P01AtanP5 : Rat := ((121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082P01AtanP6 : Rat := ((19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082P01AtanH6_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 6 0 = q11EdgeS000G013082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P01AtanH5_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 5 1 = q11EdgeS000G013082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-164733602905900056609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH6)) = q11EdgeS000G013082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 5 0 q11EdgeS000G013082P01AtanH6 q11EdgeS000G013082P01AtanH5 q11EdgeS000G013082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c53f444cfce37ee : q11EdgeS000G013082P01AtanH4 = N3.frac (13296701413334767821258455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanH4_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 4 2 = q11EdgeS000G013082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH4 = N3.frac (13296701413334767821258455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c53f444cfce37ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-164733602905900056609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-164733602905900056609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH5) = N3.frac (-164733602905900056609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-164733602905900056609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296701413334767821258455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH5)) = N3.frac (13296701413334767821258455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296701413334767821258455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296701413334767821258455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH5)) = q11EdgeS000G013082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 4 1 q11EdgeS000G013082P01AtanH5 q11EdgeS000G013082P01AtanH4 q11EdgeS000G013082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd36273e4a378d01 : q11EdgeS000G013082P01AtanH3 = N3.frac (16074814355671701181586468966813229248232275844551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanH3_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 3 3 = q11EdgeS000G013082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH3 = N3.frac (16074814355671701181586468966813229248232275844551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd36273e4a378d01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH4 = N3.frac (13296701413334767821258455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c53f444cfce37ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-164733602905900056609 : Int) * (13296701413334767821258455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-243379281175845522009170437983423997568875455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH4) = N3.frac (-243379281175845522009170437983423997568875455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-243379281175845522009170437983423997568875455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074814355671701181586468966813229248232275844551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH4)) = N3.frac (16074814355671701181586468966813229248232275844551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074814355671701181586468966813229248232275844551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074814355671701181586468966813229248232275844551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH4)) = q11EdgeS000G013082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 3 2 q11EdgeS000G013082P01AtanH4 q11EdgeS000G013082P01AtanH3 q11EdgeS000G013082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ceda6165aa325fd : q11EdgeS000G013082P01AtanH2 = N3.frac (19433426239644475279916349254552115905430338879166926973978052746944397851) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanH2_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 2 4 = q11EdgeS000G013082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH2 = N3.frac (19433426239644475279916349254552115905430338879166926973978052746944397851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ceda6165aa325fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH3 = N3.frac (16074814355671701181586468966813229248232275844551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd36273e4a378d01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-164733602905900056609 : Int) * (16074814355671701181586468966813229248232275844551 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-378294583550469099984650723997553734396797292976313071923093454883937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH3) = N3.frac (-378294583550469099984650723997553734396797292976313071923093454883937) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-378294583550469099984650723997553734396797292976313071923093454883937 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19433426239644475279916349254552115905430338879166926973978052746944397851 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH3)) = N3.frac (19433426239644475279916349254552115905430338879166926973978052746944397851) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19433426239644475279916349254552115905430338879166926973978052746944397851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19433426239644475279916349254552115905430338879166926973978052746944397851 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH3)) = q11EdgeS000G013082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 2 3 q11EdgeS000G013082P01AtanH3 q11EdgeS000G013082P01AtanH2 q11EdgeS000G013082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3245f09ded8c687f : q11EdgeS000G013082P01AtanH1 = N3.frac (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanH1_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 1 5 = q11EdgeS000G013082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH1 = N3.frac (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3245f09ded8c687f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH2 = N3.frac (19433426239644475279916349254552115905430338879166926973978052746944397851) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ceda6165aa325fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-164733602905900056609 : Int) * (19433426239644475279916349254552115905430338879166926973978052746944397851 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-3201338321262691542861334627502706860306407833315883920837737654437432205096807266996317947259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH2) = N3.frac (-3201338321262691542861334627502706860306407833315883920837737654437432205096807266996317947259) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-3201338321262691542861334627502706860306407833315883920837737654437432205096807266996317947259 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH2)) = N3.frac (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH2)) = q11EdgeS000G013082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 1 4 q11EdgeS000G013082P01AtanH2 q11EdgeS000G013082P01AtanH1 q11EdgeS000G013082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84972054e2bebb9f : q11EdgeS000G013082P01AtanH0 = N3.frac (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanH0_exact : hsum (-q11EdgeS000G013082P01AtanDown ^ 2) 0 6 = q11EdgeS000G013082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge8 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (-164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P01AtanH0 = N3.frac (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84972054e2bebb9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P01AtanH1 = N3.frac (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3245f09ded8c687f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-164733602905900056609 : Int) * (117469682960686266457097609835442858182567829506115954695324775217258772621319939829461925827669903 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-6450401368775888503112146412918903971118617522012439284400788883864054465654646024662040525086308933825643435421846309 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH1) = N3.frac (-6450401368775888503112146412918903971118617522012439284400788883864054465654646024662040525086308933825643435421846309) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-6450401368775888503112146412918903971118617522012439284400788883864054465654646024662040525086308933825643435421846309 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH1)) = N3.frac (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P01AtanDown ^ 2)) * q11EdgeS000G013082P01AtanH1)) = q11EdgeS000G013082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P01AtanDown ^ 2) 0 5 q11EdgeS000G013082P01AtanH1 q11EdgeS000G013082P01AtanH0 q11EdgeS000G013082P01AtanH1_exact hBridge33
theorem q11EdgeS000G013082P01AtanP0_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a421e378c847790 : q11EdgeS000G013082P01AtanP1 = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP1_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP1 = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a421e378c847790
  have hBridge2 : q11EdgeS000G013082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP0 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164733602905900056609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (164733602905900056609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP0 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 0 q11EdgeS000G013082P01AtanP0 q11EdgeS000G013082P01AtanP1 q11EdgeS000G013082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7663b7b7e482fb7 : q11EdgeS000G013082P01AtanP2 = N3.frac (27137159926358763575063863800189404578881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP2_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP2 = N3.frac (27137159926358763575063863800189404578881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7663b7b7e482fb7
  have hBridge2 : q11EdgeS000G013082P01AtanP1 = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a421e378c847790
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164733602905900056609 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27137159926358763575063863800189404578881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP1 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (27137159926358763575063863800189404578881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27137159926358763575063863800189404578881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27137159926358763575063863800189404578881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP1 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 1 q11EdgeS000G013082P01AtanP1 q11EdgeS000G013082P01AtanP2 q11EdgeS000G013082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b09ee7a1ebce2780 : q11EdgeS000G013082P01AtanP3 = N3.frac (4470402127302688581482557857736210335896207732292301705874529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP3_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP3 = N3.frac (4470402127302688581482557857736210335896207732292301705874529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b09ee7a1ebce2780
  have hBridge2 : q11EdgeS000G013082P01AtanP2 = N3.frac (27137159926358763575063863800189404578881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7663b7b7e482fb7
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27137159926358763575063863800189404578881 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4470402127302688581482557857736210335896207732292301705874529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP2 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (4470402127302688581482557857736210335896207732292301705874529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4470402127302688581482557857736210335896207732292301705874529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4470402127302688581482557857736210335896207732292301705874529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP2 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 2 q11EdgeS000G013082P01AtanP2 q11EdgeS000G013082P01AtanP3 q11EdgeS000G013082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f05d4ca79a49a524 : q11EdgeS000G013082P01AtanP4 = N3.frac (736425448868771974500391866521236566931162909758268066311475354910101088951212161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP4_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP4 = N3.frac (736425448868771974500391866521236566931162909758268066311475354910101088951212161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f05d4ca79a49a524
  have hBridge2 : q11EdgeS000G013082P01AtanP3 = N3.frac (4470402127302688581482557857736210335896207732292301705874529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b09ee7a1ebce2780
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4470402127302688581482557857736210335896207732292301705874529 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (736425448868771974500391866521236566931162909758268066311475354910101088951212161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP3 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (736425448868771974500391866521236566931162909758268066311475354910101088951212161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (736425448868771974500391866521236566931162909758268066311475354910101088951212161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (736425448868771974500391866521236566931162909758268066311475354910101088951212161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP3 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 3 q11EdgeS000G013082P01AtanP3 q11EdgeS000G013082P01AtanP4 q11EdgeS000G013082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96cef97d594d0431 : q11EdgeS000G013082P01AtanP5 = N3.frac (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP5_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP5 = N3.frac (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96cef97d594d0431
  have hBridge2 : q11EdgeS000G013082P01AtanP4 = N3.frac (736425448868771974500391866521236566931162909758268066311475354910101088951212161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f05d4ca79a49a524
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (736425448868771974500391866521236566931162909758268066311475354910101088951212161 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP4 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP4 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 4 q11EdgeS000G013082P01AtanP4 q11EdgeS000G013082P01AtanP5 q11EdgeS000G013082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c366d9f82c4cbed8 : q11EdgeS000G013082P01AtanP6 = N3.frac (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanP6_exact : (q11EdgeS000G013082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P01AtanP6 = N3.frac (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c366d9f82c4cbed8
  have hBridge2 : q11EdgeS000G013082P01AtanP5 = N3.frac (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96cef97d594d0431
  have hBridge3 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12834858897 : Int) * (12834858897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164733602905900056609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P01AtanDown ^ 2) = (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanDown) := pow_two q11EdgeS000G013082P01AtanDown
  have hBridge10 : (q11EdgeS000G013082P01AtanDown ^ 2) = N3.frac (164733602905900056609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121314017463747488494630469295764205538955930056901745201280388925931828406424524134549563089069222049 : Int) * (164733602905900056609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P01AtanP5 * (q11EdgeS000G013082P01AtanDown ^ 2)) = N3.frac (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P01AtanP5 * (q11EdgeS000G013082P01AtanDown ^ 2)) = q11EdgeS000G013082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P01AtanDown ^ 2) 5 q11EdgeS000G013082P01AtanP5 q11EdgeS000G013082P01AtanP6 q11EdgeS000G013082P01AtanP5_exact hBridge19
def q11EdgeS000G013082P01AtanSeries : QI := ⟨((28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Rat) / (715 * 2 ^ 520)), ((28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G013082P01AtanShifted : QI := ⟨((28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Rat) / (715 * 2 ^ 520)), ((28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS000G013082P01AtanPositive : QI := ⟨((72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Rat) / (13637542724609375 * 2 ^ 520)), ((72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G013082P01AtanValue : QI := ⟨((1714274550211 : Rat) / 1099511627776), ((1714274550213 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ef96097d93cc1199 : q11EdgeS000G013082P01AtanSeries.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8bf96e02225040a : q11EdgeS000G013082P01AtanSeries.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanSeries_exact : atser q11EdgeS000G013082P01AtanRatio = q11EdgeS000G013082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P01AtanRatio q11EdgeS000G013082P01AtanDown q11EdgeS000G013082P01AtanUp q11EdgeS000G013082P01AtanH0 q11EdgeS000G013082P01AtanP6 q11EdgeS000G013082P01AtanSeries
    q11EdgeS000G013082P01AtanDown_exact q11EdgeS000G013082P01AtanUp_exact q11EdgeS000G013082P01AtanH0_exact q11EdgeS000G013082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01AtanDown = N3.frac (12834858897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P01AtanUp = N3.frac (6417429449) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082P01AtanH0 = N3.frac (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84972054e2bebb9f
  have hBridge7 : q11EdgeS000G013082P01AtanP6 = N3.frac (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c366d9f82c4cbed8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12834858897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12834858897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (12834858897 : Int) * (142017292893411196542572442313752734184162699988085280766401863820851755156460611058605832389882494420040848815065690289371 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (1822771915220853568623851550497688545801676666437618159839395940538441563787964100875603656265374106291614143517477782649979883883787 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) = N3.frac (1822771915220853568623851550497688545801676666437618159839395940538441563787964100875603656265374106291614143517477782649979883883787) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12834858897 : Int) * (19984495179792403486048099298608959248669591839189577840396669048720459727119411863275132847962955710573615661308690971841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) = N3.frac (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat)) = N3.frac (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1822771915220853568623851550497688545801676666437618159839395940538441563787964100875603656265374106291614143517477782649979883883787 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) - ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat))) = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1822771915220853568623851550497688545801676666437618159839395940538441563787964100875603656265374106291614143517477782649979883883787 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (256498175760412144495918262652690660336697346230580946414489233749134318994548775534764186392534290428272727944006390983357035319377 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (28646748410525670935346883283453572502738587658020999649556539633003894108323050332776356727658304802174491559852484166582448069789945968960314518321859756391 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) + ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat))) = N3.frac (28646748410525670935346883283453572502738587658020999649556539633003894108323050332776356727658304802174491559852484166582448069789945968960314518321859756391) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6417429449 : Int) * 1099511627776 - (12834858897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082P01AtanUp - q11EdgeS000G013082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((28646748410525670935346883283453572502738587658020999649556539633003894108323050332776356727658304802174491559852484166582448069789945968960314518321859756391 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) + ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P01AtanUp - q11EdgeS000G013082P01AtanDown)) = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P01AtanSeries.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef96097d93cc1199
  have hBridge52 : q11EdgeS000G013082P01AtanSeries.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8bf96e02225040a
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) - ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat))) = q11EdgeS000G013082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanH0) + ((q11EdgeS000G013082P01AtanDown * q11EdgeS000G013082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P01AtanUp - q11EdgeS000G013082P01AtanDown)) = q11EdgeS000G013082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e349f4aa0c7cd4e : q11EdgeS000G013082P01AtanShifted.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_038b3d4b18481d0e : q11EdgeS000G013082P01AtanShifted.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanShifted_exact : atanS q11EdgeS000G013082P01AtanReduced = q11EdgeS000G013082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P01AtanReduced q11EdgeS000G013082P01AtanRatio q11EdgeS000G013082P01AtanIndex q11EdgeS000G013082P01AtanSeries q11EdgeS000G013082P01AtanShifted
    q11EdgeS000G013082P01AtanIndex_exact q11EdgeS000G013082P01AtanRatio_exact q11EdgeS000G013082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01AtanSeries.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef96097d93cc1199
  have hBridge5 : q11EdgeS000G013082P01AtanSeries.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8bf96e02225040a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P01AtanSeries.lo) = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P01AtanSeries.hi) = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P01AtanShifted.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e349f4aa0c7cd4e
  have hBridge17 : q11EdgeS000G013082P01AtanShifted.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_038b3d4b18481d0e
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P01AtanSeries.lo) = q11EdgeS000G013082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P01AtanSeries.hi) = q11EdgeS000G013082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_648f6878fb7bb31f : q11EdgeS000G013082P01AtanPositive.lo = N3.frac (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d288923673b8274 : q11EdgeS000G013082P01AtanPositive.hi = N3.frac (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P01AtanPositive_exact : atanP q11EdgeS000G013082P01AtanMagnitude = q11EdgeS000G013082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P01AtanMagnitude q11EdgeS000G013082P01AtanReduced q11EdgeS000G013082P01AtanShifted q11EdgeS000G013082P01AtanPositive
    q11EdgeS000G013082P01AtanReduced_exact q11EdgeS000G013082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01AtanMagnitude = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt7 : (1 : Int) * 148202216250000000 < (12695898048247665103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12547695831997665102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P01AtanShifted.lo = N3.frac (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e349f4aa0c7cd4e
  have hBridge24 : q11EdgeS000G013082P01AtanShifted.hi = N3.frac (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_038b3d4b18481d0e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (28646748412757721148822817728891414522040701566631247321561994005868191334455191126032489146044323665864888319231760422334253805160191271571005642315857232231 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P01AtanShifted.hi) = N3.frac (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (28646748410525670935346855068654238857402693107012107853583902596295808744418944738960644322883215401809182735791980987810500959789872128257306349047974624921 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P01AtanShifted.lo) = N3.frac (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P01AtanPositive.lo = N3.frac (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_648f6878fb7bb31f
  have hBridge46 : q11EdgeS000G013082P01AtanPositive.hi = N3.frac (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d288923673b8274
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P01AtanShifted.hi) = q11EdgeS000G013082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P01AtanShifted.lo) = q11EdgeS000G013082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P01AtanValue_exact : atanI q11EdgeS000G013082P01AtanArgument = q11EdgeS000G013082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P01AtanArgument q11EdgeS000G013082P01AtanMagnitude q11EdgeS000G013082P01AtanPositive q11EdgeS000G013082P01AtanValue
    q11EdgeS000G013082P01AtanMagnitude_exact q11EdgeS000G013082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01AtanArgument = N3.frac (12695898048247665103) (148202216250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt7 : (0 : Int) * 148202216250000000 ≤ (12695898048247665103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12695898048247665103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P01AtanPositive.lo = N3.frac (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_648f6878fb7bb31f
  have hBridge10 : q11EdgeS000G013082P01AtanPositive.hi = N3.frac (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d288923673b8274
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1714274550211 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21400457331674423989919787290103137605277672571245500324998945425825605032186774407724804703894243758098496216433163747476514070917518937065957636012455349843059503964094464 rfl
  have hInt13 : (72981774821392908204111225794960422034140633847771620263713953771246339706116055733791886915767844791647123436962202513145551865766600462482700375934353308018104744541999989 : Int) * 1099511627776 < ((1714274550211 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25409028361240404751268825374531530271420308687170326164612121137949108256400071727105957616366185689159183366590945267955292697688642183596640308515621450156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P01AtanPositive.lo) = N3.frac (1714274550211) 1099511627776 := root129_rdn_cert (1714274550211 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1714274550213 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21400457589012884745019141916700559539289829375668252559932923210011052328401973033122793747692452313202376869088104092022657823744981637530899090549476818188546876477800447 rfl
  have hInt17 : (72981774821435481183575695484858352952455913925476567350884501390275929187647749188922769241197463979139966701372643519835494607198458356942521215755546547385112497448234123 : Int) * 1099511627776 ≤ (1714274550213 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25409028103901943996169470747934108337408151882747573929678143353763660960184873101707968572567977134055302713936004923409148944861179483131698853978599981811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G013082P01AtanPositive.hi) = N3.frac (1714274550213) 1099511627776 := root129_rup_cert (1714274550213 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P01AtanValue.lo = N3.frac (1714274550211) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P01AtanValue.hi = N3.frac (1714274550213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714274550211 : Int) * 1099511627776 = (1714274550211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P01AtanPositive.lo) = q11EdgeS000G013082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714274550213 : Int) * 1099511627776 = (1714274550213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P01AtanPositive.hi) = q11EdgeS000G013082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P01 : EV := ⟨⟨((-609992492121 : Rat) / 1099511627776), ((-609992492117 : Rat) / 1099511627776)⟩, ⟨((1558356306029 : Rat) / 2199023255552), ((1558356306031 : Rat) / 2199023255552)⟩, ⟨((1714274550211 : Rat) / 1099511627776), ((1714274550213 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P01AtU_exact : edge q11EdgeS000G013082P01U q11EdgeS000G013082Y = q11EdgeS000G013082P01 := by
  refine q11Edge082_exact q11EdgeS000G013082P01U q11EdgeS000G013082Y q11EdgeS000G013082P01LogArgument q11EdgeS000G013082P01AtanArgument q11EdgeS000G013082P01LogValue q11EdgeS000G013082P01AtanValue q11EdgeS000G013082P01
    q11EdgeS000G013082P01LogArgument_exact q11EdgeS000G013082P01AtanArgument_exact q11EdgeS000G013082P01LogValue_exact q11EdgeS000G013082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P01U = N3.frac (12695898048247665103) (6250670129002922500) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (6250670129002922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250670129002922499 rfl
  have hInt18 : (0 : Int) * 6250670129002922500 ≤ (12695898048247665103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12695898048247665103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P01LogValue.lo = N3.frac (1558356306029) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P01LogValue.hi = N3.frac (1558356306031) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558356306029 : Int) * (2199023255552 : Int) = (1558356306029 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) = N3.frac (1558356306029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558356306031 : Int) * (2199023255552 : Int) = (1558356306031 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) = N3.frac (1558356306031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P01AtanValue.lo = N3.frac (1714274550211) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P01AtanValue.hi = N3.frac (1714274550213) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558356306029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640666949523 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640666949523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12695898048247665103 : Int) * (-640666949523 : Int) * (13745368976461646451672350720000 : Int) = (-8133842274025841077146309595869 : Int) * 6250670129002922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) - (1 : Rat))) = N3.frac (-8133842274025841077146309595869) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1714274550211 : Int) * (85908556102885290322952192 : Int) = (3175741095028026314109375 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.lo) = N3.frac (3175741095028026314109375) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8133842274025841077146309595869 : Int) * 85908556102885290322952192 + (3175741095028026314109375 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (-7625723698821356866888809595869 : Int) * 13745368976461646451672350720000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.lo)) = N3.frac (-7625723698821356866888809595869) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558356306031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640666949521 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640666949521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12695898048247665103 : Int) * (-640666949521 : Int) * (13745368976461646451672350720000 : Int) = (-8133842274000449281049814265663 : Int) * 6250670129002922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) - (1 : Rat))) = N3.frac (-8133842274000449281049814265663) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1714274550213 : Int) * (85908556102885290322952192 : Int) = (3175741095031731369515625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.hi) = N3.frac (3175741095031731369515625) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8133842274000449281049814265663 : Int) * 85908556102885290322952192 + (3175741095031731369515625 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (-7625723698795372261927314265663 : Int) * 13745368976461646451672350720000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.hi)) = N3.frac (-7625723698795372261927314265663) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-609992492121 : Int) * 13745368976461646451672350720000 ≤ (-7625723698821356866888809595869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13429046284523608290295761862656 rfl
  have hInt80 : (-7625723698821356866888809595869 : Int) * 1099511627776 < ((-609992492121 : Int)+1) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316322691938038161376588857343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.lo))) = N3.frac (-609992492121) 1099511627776 := root129_rdn_cert (-609992492121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-609992492117 : Int)-1) * 13745368976461646451672350720000 < (-7625723698795372261927314265663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763314653468725253100391104511 rfl
  have hInt84 : (-7625723698795372261927314265663 : Int) * 1099511627776 ≤ (-609992492117 : Int) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12982054322992921198571959615488 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.hi))) = N3.frac (-609992492117) 1099511627776 := root129_rup_cert (-609992492117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P01.g.lo = N3.frac (-609992492121) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-609992492121 : Int) * 1099511627776 = (-609992492121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.lo))) = q11EdgeS000G013082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P01.g.hi = N3.frac (-609992492117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-609992492117 : Int) * 1099511627776 = (-609992492117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P01AtanValue.hi))) = q11EdgeS000G013082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P01.l.lo = N3.frac (1558356306029) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558356306029 : Int) * 2199023255552 = (1558356306029 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.lo) = q11EdgeS000G013082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P01.l.hi = N3.frac (1558356306031) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558356306031 : Int) * 2199023255552 = (1558356306031 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P01LogValue.hi) = q11EdgeS000G013082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P01.a.lo = N3.frac (1714274550211) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714274550211 : Int) * 1099511627776 = (1714274550211 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P01AtanValue.lo = q11EdgeS000G013082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P01.a.hi = N3.frac (1714274550213) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714274550213 : Int) * 1099511627776 = (1714274550213 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P01AtanValue.hi = q11EdgeS000G013082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P01_exact : edge (q11EdgeS000G013082X - pinnedEdge 1) q11EdgeS000G013082Y = q11EdgeS000G013082P01 := by
  rw [q11EdgeS000G013082P01U_exact]
  exact q11EdgeS000G013082P01AtU_exact

end Li2Lean.P0.Q11Data
end
