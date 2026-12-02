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
def q11EdgeS000G013082P05U : Rat := ((9570562983746203853 : Rat) / 6250670129002922500)
def q11EdgeS000G013082P05LogArgument : Rat := ((91617639722754452000206867188232045609 : Rat) / 39070877061609411807904013541006250000)
def q11EdgeS000G013082P05AtanArgument : Rat := ((9570562983746203853 : Rat) / 148202216250000000)
theorem q11EdgeS000G013082P05U_exact : q11EdgeS000G013082X - pinnedEdge 5 = q11EdgeS000G013082P05U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (28 : Int) * 12501340258005845000) * (6250670129002922500 : Int) = (9570562983746203853 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 5) = N3.frac (9570562983746203853) (6250670129002922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P05U = N3.frac (9570562983746203853) (6250670129002922500) := rfl
  have hInt9 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9570562983746203853 : Int) * 6250670129002922500 = (9570562983746203853 : Int) * 6250670129002922500 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 5) = q11EdgeS000G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P05LogArgument_exact : q11EdgeS000G013082P05U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P05LogArgument := by
  have hBridge1 : q11EdgeS000G013082P05U = N3.frac (9570562983746203853) (6250670129002922500) := rfl
  have hInt2 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9570562983746203853 : Int) * (9570562983746203853 : Int) * (39070877061609411807904013541006250000 : Int) = (91595675825853040236144367188232045609 : Int) * 6250670129002922500 * 6250670129002922500 := rfl
  have hBridge6 : (q11EdgeS000G013082P05U * q11EdgeS000G013082P05U) = N3.frac (91595675825853040236144367188232045609) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05U ^ 2) = (q11EdgeS000G013082P05U * q11EdgeS000G013082P05U) := pow_two q11EdgeS000G013082P05U
  have hBridge8 : (q11EdgeS000G013082P05U ^ 2) = N3.frac (91595675825853040236144367188232045609) (39070877061609411807904013541006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((91595675825853040236144367188232045609 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 39070877061609411807904013541006250000) * (39070877061609411807904013541006250000 : Int) = (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P05U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P05LogArgument = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := rfl
  have hInt23 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 = (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 := rfl
  have hBridge26 : ((q11EdgeS000G013082P05U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P05AtanArgument_exact : q11EdgeS000G013082P05U / q11EdgeS000G013082Y = q11EdgeS000G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P05U = N3.frac (9570562983746203853) (6250670129002922500) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9570562983746203853 : Int) * 2500268051601169 * (148202216250000000 : Int) = (9570562983746203853 : Int) * 6250670129002922500 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P05U / q11EdgeS000G013082Y) = N3.frac (9570562983746203853) (148202216250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P05AtanArgument = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hInt10 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9570562983746203853 : Int) * 148202216250000000 = (9570562983746203853 : Int) * 148202216250000000 := rfl
  have hBridge13 : (q11EdgeS000G013082P05U / q11EdgeS000G013082Y) = q11EdgeS000G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P05LogK : Int := 1
def q11EdgeS000G013082P05LogDown : Rat := ((1289127193455 : Rat) / 1099511627776)
def q11EdgeS000G013082P05LogUp : Rat := ((80570449591 : Rat) / 68719476736)
def q11EdgeS000G013082P05LogY : Rat := ((189615565679 : Rat) / 2388638821231)
theorem q11EdgeS000G013082P05LogK_exact : logRed q11EdgeS000G013082P05LogArgument = q11EdgeS000G013082P05LogK := by
  have hBridge1 : q11EdgeS000G013082P05LogArgument = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := rfl
  have hInt2 : (39070877061609411807904013541006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6803575268549135004906347128427308711 : Int) * 91617639722754452000206867188232045609 + (15953762870428403051569356845340121292 : Int) * 39070877061609411807904013541006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P05LogArgument.num = (91617639722754452000206867188232045609 : Int) ∧ q11EdgeS000G013082P05LogArgument.den = (39070877061609411807904013541006250000 : Nat) := N3.canonical hInt2 (-6803575268549135004906347128427308711) (15953762870428403051569356845340121292) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 91617639722754452000206867188232045609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91617639722754452000206867188232045609 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91617639722754452000206867188232045609 = 126 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91617639722754452000206867188232045609 : Int) * 1 * (156283508246437647231616054164025000000 : Int) = (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P05LogArgument / pow2z (2 : Int)) = N3.frac (91617639722754452000206867188232045609) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91617639722754452000206867188232045609 : Int) * 3 ≤ (4 : Int) * 156283508246437647231616054164025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 350281113817487232925843615091403863173 rfl
  have hBridge42 : (q11EdgeS000G013082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (91617639722754452000206867188232045609 : Int) * 3 < (2 : Int) * 156283508246437647231616054164025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37714097324611938462611506763353863172 rfl
  have hBridge46 : (q11EdgeS000G013082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91617639722754452000206867188232045609 : Int) - (Nat.log2 39070877061609411807904013541006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G013082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS000G013082P05LogDown_exact : rdn (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK) = q11EdgeS000G013082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogArgument = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := rfl
  have hInt10 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78141754123218823615808027082012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91617639722754452000206867188232045609 : Int) * 1 * (78141754123218823615808027082012500000 : Int) = (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK) = N3.frac (91617639722754452000206867188232045609) (78141754123218823615808027082012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78141754123218823615808027082012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289127193455 : Int) * 78141754123218823615808027082012500000 ≤ (91617639722754452000206867188232045609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45108526425034506571053420929675735584 rfl
  have hInt18 : (91617639722754452000206867188232045609 : Int) * 1099511627776 < ((1289127193455 : Int)+1) * 78141754123218823615808027082012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33033227698184317044754606152336764415 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK)) = N3.frac (1289127193455) 1099511627776 := root129_rdn_cert (1289127193455 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P05LogDown = N3.frac (1289127193455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289127193455 : Int) * 1099511627776 = (1289127193455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK)) = q11EdgeS000G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P05LogUp_exact : rup (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK) = q11EdgeS000G013082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogArgument = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := rfl
  have hInt10 : (39070877061609411807904013541006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78141754123218823615808027082012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91617639722754452000206867188232045609 : Int) * 1 * (78141754123218823615808027082012500000 : Int) = (91617639722754452000206867188232045609 : Int) * 39070877061609411807904013541006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK) = N3.frac (91617639722754452000206867188232045609) (78141754123218823615808027082012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78141754123218823615808027082012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289127193456 : Int)-1) * 78141754123218823615808027082012500000 < (91617639722754452000206867188232045609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45108526425034506571053420929675735583 rfl
  have hInt18 : (91617639722754452000206867188232045609 : Int) * 1099511627776 ≤ (1289127193456 : Int) * 78141754123218823615808027082012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33033227698184317044754606152336764416 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK)) = N3.frac (1289127193456) 1099511627776 := root129_rup_cert (1289127193456 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P05LogUp = N3.frac (80570449591) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289127193456 : Int) * 68719476736 = (80570449591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P05LogArgument / pow2z q11EdgeS000G013082P05LogK)) = q11EdgeS000G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P05LogY_exact : logCoordinate q11EdgeS000G013082P05LogDown = q11EdgeS000G013082P05LogY := by
  have hBridge1 : q11EdgeS000G013082P05LogDown = N3.frac (1289127193455) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289127193455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189615565679 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P05LogDown - (1 : Rat)) = N3.frac (189615565679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289127193455 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388638821231 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P05LogDown + (1 : Rat)) = N3.frac (2388638821231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189615565679 : Int) * 1099511627776 * (2388638821231 : Int) = (189615565679 : Int) * 1099511627776 * (2388638821231 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P05LogDown - (1 : Rat)) / (q11EdgeS000G013082P05LogDown + (1 : Rat))) = N3.frac (189615565679) (2388638821231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P05LogDown = ((q11EdgeS000G013082P05LogDown - (1 : Rat)) / (q11EdgeS000G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P05LogDown = N3.frac (189615565679) (2388638821231) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt23 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189615565679 : Int) * 2388638821231 = (189615565679 : Int) * 2388638821231 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P05LogDown = q11EdgeS000G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P05LogH0 : Rat := ((20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188 : Rat) / 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465)
def q11EdgeS000G013082P05LogH1 : Rat := ((1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603 : Rat) / 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065)
def q11EdgeS000G013082P05LogH2 : Rat := ((129299295295851192369210349310383694196438549104069134381226660714289779084128 : Rat) / 643585361178234075567260556651721146546020740557798651241010978673507621202665)
def q11EdgeS000G013082P05LogH3 : Rat := ((3238705257255161044441920970808018136799599474525359 : Rat) / 22559796620522206947221301080697367335240919934142453)
def q11EdgeS000G013082P05LogH4 : Rat := ((63085136165939937404488340 : Rat) / 564853946410890296459180739)
def q11EdgeS000G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P05LogP1 : Rat := ((35954062747767162731041 : Rat) / 5705595418291821176355361)
def q11EdgeS000G013082P05LogP2 : Rat := ((1292694628070378419947604535915152285704943681 : Rat) / 32553819077232621857462194921641222705975353440321)
def q11EdgeS000G013082P05LogP3 : Rat := ((46477623771343920384103391185236555036194523832529969805231055501921 : Rat) / 185738920974959329168040564690251413144594730319711010459166227611401910881)
def q11EdgeS000G013082P05LogP4 : Rat := ((1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761 : Rat) / 1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041)
def q11EdgeS000G013082P05LogP5 : Rat := ((60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201 : Rat) / 6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801)
def q11EdgeS000G013082P05LogP6 : Rat := ((2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241 : Rat) / 34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161)
theorem q11EdgeS000G013082P05LogH6_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 6 0 = q11EdgeS000G013082P05LogH6 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P05LogH5_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 5 1 = q11EdgeS000G013082P05LogH5 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705595418291821176355361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH6)) = q11EdgeS000G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 5 0 q11EdgeS000G013082P05LogH6 q11EdgeS000G013082P05LogH5 q11EdgeS000G013082P05LogH6_exact hBridge32
theorem q11EdgeS000G013082P05LogH4_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 4 2 = q11EdgeS000G013082P05LogH4 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH4 = N3.frac (63085136165939937404488340) (564853946410890296459180739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62761549601210032939908971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (1 : Int) * (62761549601210032939908971 : Int) = (35954062747767162731041 : Int) * 5705595418291821176355361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH5) = N3.frac (35954062747767162731041) (62761549601210032939908971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62761549601210032939908971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564853946410890296459180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62761549601210032939908971 + (35954062747767162731041 : Int) * 9) * (564853946410890296459180739 : Int) = (63085136165939937404488340 : Int) * 9 * 62761549601210032939908971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH5)) = N3.frac (63085136165939937404488340) (564853946410890296459180739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564853946410890296459180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564853946410890296459180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63085136165939937404488340 : Int) * 564853946410890296459180739 = (63085136165939937404488340 : Int) * 564853946410890296459180739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH5)) = q11EdgeS000G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 4 1 q11EdgeS000G013082P05LogH5 q11EdgeS000G013082P05LogH4 q11EdgeS000G013082P05LogH5_exact hBridge32
theorem q11EdgeS000G013082P05LogH3_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 3 3 = q11EdgeS000G013082P05LogH3 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH3 = N3.frac (3238705257255161044441920970808018136799599474525359) (22559796620522206947221301080697367335240919934142453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH4 = N3.frac (63085136165939937404488340) (564853946410890296459180739) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564853946410890296459180739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3222828088646029563888757297242481047891559990591779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (63085136165939937404488340 : Int) * (3222828088646029563888757297242481047891559990591779 : Int) = (2268166944161640079023381937933869844005640561940 : Int) * 5705595418291821176355361 * 564853946410890296459180739 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH4) = N3.frac (2268166944161640079023381937933869844005640561940) (3222828088646029563888757297242481047891559990591779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3222828088646029563888757297242481047891559990591779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22559796620522206947221301080697367335240919934142453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3222828088646029563888757297242481047891559990591779 + (2268166944161640079023381937933869844005640561940 : Int) * 7) * (22559796620522206947221301080697367335240919934142453 : Int) = (3238705257255161044441920970808018136799599474525359 : Int) * 7 * 3222828088646029563888757297242481047891559990591779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH4)) = N3.frac (3238705257255161044441920970808018136799599474525359) (22559796620522206947221301080697367335240919934142453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22559796620522206947221301080697367335240919934142453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22559796620522206947221301080697367335240919934142453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3238705257255161044441920970808018136799599474525359 : Int) * 22559796620522206947221301080697367335240919934142453 = (3238705257255161044441920970808018136799599474525359 : Int) * 22559796620522206947221301080697367335240919934142453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH4)) = q11EdgeS000G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 3 2 q11EdgeS000G013082P05LogH4 q11EdgeS000G013082P05LogH3 q11EdgeS000G013082P05LogH4_exact hBridge32
theorem q11EdgeS000G013082P05LogH2_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 2 4 = q11EdgeS000G013082P05LogH2 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH2 = N3.frac (129299295295851192369210349310383694196438549104069134381226660714289779084128) (643585361178234075567260556651721146546020740557798651241010978673507621202665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH3 = N3.frac (3238705257255161044441920970808018136799599474525359) (22559796620522206947221301080697367335240919934142453) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22559796620522206947221301080697367335240919934142453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128717072235646815113452111330344229309204148111559730248202195734701524240533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (3238705257255161044441920970808018136799599474525359 : Int) * (128717072235646815113452111330344229309204148111559730248202195734701524240533 : Int) = (116444612040875451151647596007892977446880198501880826604892995917650968719 : Int) * 5705595418291821176355361 * 22559796620522206947221301080697367335240919934142453 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH3) = N3.frac (116444612040875451151647596007892977446880198501880826604892995917650968719) (128717072235646815113452111330344229309204148111559730248202195734701524240533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128717072235646815113452111330344229309204148111559730248202195734701524240533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643585361178234075567260556651721146546020740557798651241010978673507621202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128717072235646815113452111330344229309204148111559730248202195734701524240533 + (116444612040875451151647596007892977446880198501880826604892995917650968719 : Int) * 5) * (643585361178234075567260556651721146546020740557798651241010978673507621202665 : Int) = (129299295295851192369210349310383694196438549104069134381226660714289779084128 : Int) * 5 * 128717072235646815113452111330344229309204148111559730248202195734701524240533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH3)) = N3.frac (129299295295851192369210349310383694196438549104069134381226660714289779084128) (643585361178234075567260556651721146546020740557798651241010978673507621202665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643585361178234075567260556651721146546020740557798651241010978673507621202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643585361178234075567260556651721146546020740557798651241010978673507621202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129299295295851192369210349310383694196438549104069134381226660714289779084128 : Int) * 643585361178234075567260556651721146546020740557798651241010978673507621202665 = (129299295295851192369210349310383694196438549104069134381226660714289779084128 : Int) * 643585361178234075567260556651721146546020740557798651241010978673507621202665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH3)) = q11EdgeS000G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 2 3 q11EdgeS000G013082P05LogH3 q11EdgeS000G013082P05LogH2 q11EdgeS000G013082P05LogH3_exact hBridge32
theorem q11EdgeS000G013082P05LogH1_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 1 5 = q11EdgeS000G013082P05LogH1 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH1 = N3.frac (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603) (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH2 = N3.frac (129299295295851192369210349310383694196438549104069134381226660714289779084128) (643585361178234075567260556651721146546020740557798651241010978673507621202665) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643585361178234075567260556651721146546020740557798651241010978673507621202665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (129299295295851192369210349310383694196438549104069134381226660714289779084128 : Int) * (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) = (4648834976309109299718198414762023190561966884236676669835007639008829231404721554516468196176017248 : Int) * 5705595418291821176355361 * 643585361178234075567260556651721146546020740557798651241010978673507621202665 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH2) = N3.frac (4648834976309109299718198414762023190561966884236676669835007639008829231404721554516468196176017248) (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 + (4648834976309109299718198414762023190561966884236676669835007639008829231404721554516468196176017248 : Int) * 3) * (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) = (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603 : Int) * 3 * 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH2)) = N3.frac (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603) (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603 : Int) * 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 = (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603 : Int) * 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH2)) = q11EdgeS000G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 1 4 q11EdgeS000G013082P05LogH2 q11EdgeS000G013082P05LogH1 q11EdgeS000G013082P05LogH2_exact hBridge32
theorem q11EdgeS000G013082P05LogH0_exact : hsum (q11EdgeS000G013082P05LogY ^ 2) 0 6 = q11EdgeS000G013082P05LogH0 := by
  have hBridge1 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt2 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge6 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge8 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P05LogH0 = N3.frac (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188) (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P05LogH1 = N3.frac (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603) (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065) := rfl
  have hInt19 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35954062747767162731041 : Int) * (1228661397649048862657101443052481649062181843397897722561501817095337619648430018169746660333589429603 : Int) * (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) = (44175368986833204326187506850985249287412843659639221164275928890478561914078616223470859197734638403946806750361646892406723 : Int) * 5705595418291821176355361 * 3672037688018219260072149733913158877614859629540983137675000428368986371251075889845690576412240237065 := rfl
  have hBridge23 : ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH1) = N3.frac (44175368986833204326187506850985249287412843659639221164275928890478561914078616223470859197734638403946806750361646892406723) (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 + (44175368986833204326187506850985249287412843659639221164275928890478561914078616223470859197734638403946806750361646892406723 : Int) * 1) * (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) = (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188 : Int) * 1 * 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH1)) = N3.frac (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188) (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188 : Int) * 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 = (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188 : Int) * 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P05LogY ^ 2) * q11EdgeS000G013082P05LogH1)) = q11EdgeS000G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 0 5 q11EdgeS000G013082P05LogH1 q11EdgeS000G013082P05LogH0 q11EdgeS000G013082P05LogH1_exact hBridge32
theorem q11EdgeS000G013082P05LogP0_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P05LogP0 := by
  have hBridge1 : q11EdgeS000G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P05LogP1_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P05LogP1 := by
  have hBridge1 : q11EdgeS000G013082P05LogP1 = N3.frac (35954062747767162731041) (5705595418291821176355361) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35954062747767162731041 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 1 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP0 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35954062747767162731041 : Int) * 5705595418291821176355361 = (35954062747767162731041 : Int) * 5705595418291821176355361 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP0 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 0 q11EdgeS000G013082P05LogP0 q11EdgeS000G013082P05LogP1 q11EdgeS000G013082P05LogP0_exact hBridge19
theorem q11EdgeS000G013082P05LogP2_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P05LogP2 := by
  have hBridge1 : q11EdgeS000G013082P05LogP2 = N3.frac (1292694628070378419947604535915152285704943681) (32553819077232621857462194921641222705975353440321) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP1 = N3.frac (35954062747767162731041) (5705595418291821176355361) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32553819077232621857462194921641222705975353440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35954062747767162731041 : Int) * (35954062747767162731041 : Int) * (32553819077232621857462194921641222705975353440321 : Int) = (1292694628070378419947604535915152285704943681 : Int) * 5705595418291821176355361 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP1 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (1292694628070378419947604535915152285704943681) (32553819077232621857462194921641222705975353440321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32553819077232621857462194921641222705975353440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32553819077232621857462194921641222705975353440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1292694628070378419947604535915152285704943681 : Int) * 32553819077232621857462194921641222705975353440321 = (1292694628070378419947604535915152285704943681 : Int) * 32553819077232621857462194921641222705975353440321 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP1 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 1 q11EdgeS000G013082P05LogP1 q11EdgeS000G013082P05LogP2 q11EdgeS000G013082P05LogP1_exact hBridge19
theorem q11EdgeS000G013082P05LogP3_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P05LogP3 := by
  have hBridge1 : q11EdgeS000G013082P05LogP3 = N3.frac (46477623771343920384103391185236555036194523832529969805231055501921) (185738920974959329168040564690251413144594730319711010459166227611401910881) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP2 = N3.frac (1292694628070378419947604535915152285704943681) (32553819077232621857462194921641222705975353440321) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (32553819077232621857462194921641222705975353440321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185738920974959329168040564690251413144594730319711010459166227611401910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1292694628070378419947604535915152285704943681 : Int) * (35954062747767162731041 : Int) * (185738920974959329168040564690251413144594730319711010459166227611401910881 : Int) = (46477623771343920384103391185236555036194523832529969805231055501921 : Int) * 32553819077232621857462194921641222705975353440321 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP2 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (46477623771343920384103391185236555036194523832529969805231055501921) (185738920974959329168040564690251413144594730319711010459166227611401910881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185738920974959329168040564690251413144594730319711010459166227611401910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185738920974959329168040564690251413144594730319711010459166227611401910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46477623771343920384103391185236555036194523832529969805231055501921 : Int) * 185738920974959329168040564690251413144594730319711010459166227611401910881 = (46477623771343920384103391185236555036194523832529969805231055501921 : Int) * 185738920974959329168040564690251413144594730319711010459166227611401910881 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP2 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 2 q11EdgeS000G013082P05LogP2 q11EdgeS000G013082P05LogP3 q11EdgeS000G013082P05LogP2_exact hBridge19
theorem q11EdgeS000G013082P05LogP4_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P05LogP4 := by
  have hBridge1 : q11EdgeS000G013082P05LogP4 = N3.frac (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761) (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP3 = N3.frac (46477623771343920384103391185236555036194523832529969805231055501921) (185738920974959329168040564690251413144594730319711010459166227611401910881) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (185738920974959329168040564690251413144594730319711010459166227611401910881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46477623771343920384103391185236555036194523832529969805231055501921 : Int) * (35954062747767162731041 : Int) * (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 : Int) = (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761 : Int) * 185738920974959329168040564690251413144594730319711010459166227611401910881 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP3 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761) (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761 : Int) * 1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 = (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761 : Int) * 1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP3 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 3 q11EdgeS000G013082P05LogP3 q11EdgeS000G013082P05LogP4 q11EdgeS000G013082P05LogP3_exact hBridge19
theorem q11EdgeS000G013082P05LogP5_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P05LogP5 := by
  have hBridge1 : q11EdgeS000G013082P05LogP5 = N3.frac (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201) (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP4 = N3.frac (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761) (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1671059401442013994791745972086222227113232407453762947642384992101369536423867763381829761 : Int) * (35954062747767162731041 : Int) * (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 : Int) = (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201 : Int) * 1059751136513194591651414064621402273481921971007498741031746155373444840187900689710156010508583041 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP4 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201) (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201 : Int) * 6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 = (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201 : Int) * 6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP4 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 4 q11EdgeS000G013082P05LogP4 q11EdgeS000G013082P05LogP5 q11EdgeS000G013082P05LogP4_exact hBridge19
theorem q11EdgeS000G013082P05LogP6_exact : (q11EdgeS000G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P05LogP6 := by
  have hBridge1 : q11EdgeS000G013082P05LogP6 = N3.frac (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241) (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161) := rfl
  have hBridge2 : q11EdgeS000G013082P05LogP5 = N3.frac (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201) (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801) := rfl
  have hBridge3 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hInt4 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge8 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge10 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge9.trans hBridge8
  have hInt11 : (6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60081374574692407944936560107916322637805620247667088252049561790589286059965281420140150664598258360524492311201 : Int) * (35954062747767162731041 : Int) * (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 : Int) = (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241 : Int) * 6046511229019233381969900349199649493997832663248407878097954917603442335558168172203733853719372651528279949168616794032801 * 5705595418291821176355361 := rfl
  have hBridge15 : (q11EdgeS000G013082P05LogP5 * (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241) (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241 : Int) * 34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 = (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241 : Int) * 34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 := rfl
  have hBridge19 : (q11EdgeS000G013082P05LogP5 * (q11EdgeS000G013082P05LogY ^ 2)) = q11EdgeS000G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05LogY ^ 2) 5 q11EdgeS000G013082P05LogP5 q11EdgeS000G013082P05LogP6 q11EdgeS000G013082P05LogP5_exact hBridge19
def q11EdgeS000G013082P05LogPositive : QI := ⟨((937054902671 : Rat) / 1099511627776), ((937054902673 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P05LogPositive_exact : logPos q11EdgeS000G013082P05LogArgument q11EdgeS000G013082P05LogK = q11EdgeS000G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P05LogArgument q11EdgeS000G013082P05LogK q11EdgeS000G013082P05LogDown q11EdgeS000G013082P05LogUp q11EdgeS000G013082P05LogY q11EdgeS000G013082P05LogH0 q11EdgeS000G013082P05LogP6 q11EdgeS000G013082P05LogPositive
    q11EdgeS000G013082P05LogDown_exact q11EdgeS000G013082P05LogUp_exact q11EdgeS000G013082P05LogY_exact q11EdgeS000G013082P05LogH0_exact q11EdgeS000G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05LogDown = N3.frac (1289127193455) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P05LogUp = N3.frac (80570449591) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G013082P05LogY = N3.frac (189615565679) (2388638821231) := rfl
  have hBridge7 : q11EdgeS000G013082P05LogH0 = N3.frac (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188) (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465) := rfl
  have hBridge8 : q11EdgeS000G013082P05LogP6 = N3.frac (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241) (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289127193455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289127193454 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388638821231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388638821230 rfl
  have hInt15 : (0 : Int) * 2388638821231 ≤ (189615565679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189615565679 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189615565679 : Int) * (20995336777538476872851892216827770745989903021815372518773689718386406254623131332909408662335360875949436830619618838216062188 : Int) * (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) = (3981042659694071273433870500679335072917403282303873337645384223333864629074268756647926792370102153697757410839415934083703415001462445652 : Int) * 2388638821231 * 20951161408551643668525704709976785496702490178155733297609413789495927692709052716685937803137626237545490023869257191323655465 := rfl
  have hBridge21 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0) = N3.frac (3981042659694071273433870500679335072917403282303873337645384223333864629074268756647926792370102153697757410839415934083703415001462445652) (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3981042659694071273433870500679335072917403282303873337645384223333864629074268756647926792370102153697757410839415934083703415001462445652 : Int) * (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) = (7962085319388142546867741001358670145834806564607746675290768446667729258148537513295853584740204307395514821678831868167406830002924891304 : Int) * 1 * 50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) = N3.frac (7962085319388142546867741001358670145834806564607746675290768446667729258148537513295853584740204307395514821678831868167406830002924891304) (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82405523534322525526231049885768680289562061632136764336026595657450064916299898508449461327874281403606905476192739376178297450366897206872063209860905257494191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189615565679 : Int) * (2160169511430593464880188730575926573345036964532596824085475706205115573894879891647749602316916385566045355466191885635777965234690241 : Int) * (82405523534322525526231049885768680289562061632136764336026595657450064916299898508449461327874281403606905476192739376178297450366897206872063209860905257494191 : Int) = (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 2388638821231 * 34498946764942186637738399535310537430516510677479042098147720313207595450006689797284306962497285183020155142540523726274746193450328602938266196161 := rfl
  have hBridge31 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) = N3.frac (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639) (82405523534322525526231049885768680289562061632136764336026595657450064916299898508449461327874281403606905476192739376178297450366897206872063209860905257494191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388638821231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189615565679 : Int) * (189615565679 : Int) * (5705595418291821176355361 : Int) = (35954062747767162731041 : Int) * 2388638821231 * 2388638821231 := rfl
  have hBridge36 : (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) = N3.frac (35954062747767162731041) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G013082P05LogY ^ 2) = (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogY) := pow_two q11EdgeS000G013082P05LogY
  have hBridge38 : (q11EdgeS000G013082P05LogY ^ 2) = N3.frac (35954062747767162731041) (5705595418291821176355361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705595418291821176355361 - (35954062747767162731041 : Int) * 1) * (5705595418291821176355361 : Int) = (5669641355544054013624320 : Int) * 1 * 5705595418291821176355361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2)) = N3.frac (5669641355544054013624320) (5705595418291821176355361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82405523534322525526231049885768680289562061632136764336026595657450064916299898508449461327874281403606905476192739376178297450366897206872063209860905257494191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705595418291821176355361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81886241470540536868815177168117523168460875811732473278091285020839561951325925738683215956097064346478031455757332249357660242056989766027912613370632517713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669641355544054013624320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 5705595418291821176355361 * (81886241470540536868815177168117523168460875811732473278091285020839561951325925738683215956097064346478031455757332249357660242056989766027912613370632517713920 : Int) = (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 82405523534322525526231049885768680289562061632136764336026595657450064916299898508449461327874281403606905476192739376178297450366897206872063209860905257494191 * (5669641355544054013624320 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))) = N3.frac (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639) (81886241470540536868815177168117523168460875811732473278091285020839561951325925738683215956097064346478031455757332249357660242056989766027912613370632517713920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81886241470540536868815177168117523168460875811732473278091285020839561951325925738683215956097064346478031455757332249357660242056989766027912613370632517713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * (40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 : Int) = (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 1 * 81886241470540536868815177168117523168460875811732473278091285020839561951325925738683215956097064346478031455757332249357660242056989766027912613370632517713920 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2)))) = N3.frac (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639) (40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G013082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G013082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G013082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80570449591 : Int) * 1099511627776 - (1289127193455 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289127193455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289127193455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289127193455 : Int) = (1 : Int) * 1099511627776 * (1289127193455 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) / q11EdgeS000G013082P05LogDown) = N3.frac (1) (1289127193455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7962085319388142546867741001358670145834806564607746675290768446667729258148537513295853584740204307395514821678831868167406830002924891304 : Int) * 40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 - (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415) * (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) = (1504738940105678740498837628139662846863761994935357413061041417201458546255703282763940604386658797277965902051335957104692002840396266981429333584456269637638167 : Int) * 50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 * 40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) = N3.frac (1504738940105678740498837628139662846863761994935357413061041417201458546255703282763940604386658797277965902051335957104692002840396266981429333584456269637638167) (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G013082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1504738940105678740498837628139662846863761994935357413061041417201458546255703282763940604386658797277965902051335957104692002840396266981429333584456269637638167 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760) * (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Int) = (768702368739280863734785040133666994472872908643609337459841875807996514069358374035083881117521342505670895529678252462868328856582070871946673456441485818013916215043074430567 : Int) * 9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogK : Rat) * L2.lo)) = N3.frac (768702368739280863734785040133666994472872908643609337459841875807996514069358374035083881117521342505670895529678252462868328856582070871946673456441485818013916215043074430567) (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7962085319388142546867741001358670145834806564607746675290768446667729258148537513295853584740204307395514821678831868167406830002924891304 : Int) * 40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 + (409601763872441036389937606108435240664387267277013406633806327879894999947650375936550268250669389480049760691692609154787713439219386041555838639 : Int) * 50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415) * (1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552 : Int) = (300947788021173595302749339179694999607556818403308871995704679479064672955836758850783283772068296700379542261855148018826312965165155781007650588161493687017877 : Int) * 50044757490343215735374783794062533634217972976652265969546166664390469493587361274227336678920441269314116885355332551142906230523571177415 * 40943120735270268434407588584058761584230437905866236639045642510419780975662962869341607978048532173239015727878666124678830121028494883013956306685316258856960 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) = N3.frac (300947788021173595302749339179694999607556818403308871995704679479064672955836758850783283772068296700379542261855148018826312965165155781007650588161493687017877) (1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289127193455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((300947788021173595302749339179694999607556818403308871995704679479064672955836758850783283772068296700379542261855148018826312965165155781007650588161493687017877 : Int) * 1289127193455 + (1 : Int) * 1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552) * (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) = (1504738940113204615549728354263024366757095260219223526970570612461895977652936454708283766858779654764366645208798909728221294008421636984867360146409623573473257 : Int) * 1891572177969486401669630592583514785191446231251020132723908683981393881075628884563582288585842186403642526627994374960161951591516463595244781368861611159191552 * 1289127193455 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) / q11EdgeS000G013082P05LogDown)) = N3.frac (1504738940113204615549728354263024366757095260219223526970570612461895977652936454708283766858779654764366645208798909728221294008421636984867360146409623573473257) (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G013082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1504738940113204615549728354263024366757095260219223526970570612461895977652936454708283766858779654764366645208798909728221294008421636984867360146409623573473257 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760) * (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Int) = (768702368739998587110138718552132508837275814894256280345763966950335508292080686520230416216312369756839971934287185297068949870334563955732573221447640474787608718671262378393 : Int) * 9457860889847432008348152962917573925957231156255100663619543419906969405378144422817911442929210932018212633139971874800809757957582317976223906844308055795957760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) / q11EdgeS000G013082P05LogDown)) + ((q11EdgeS000G013082P05LogK : Rat) * L2.hi)) = N3.frac (768702368739998587110138718552132508837275814894256280345763966950335508292080686520230416216312369756839971934287185297068949870334563955732573221447640474787608718671262378393) (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937054902671 : Int) * 901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 ≤ (768702368739280863734785040133666994472872908643609337459841875807996514069358374035083881117521342505670895529678252462868328856582070871946673456441485818013916215043074430567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 529003092575165505214051417969429261960126357852121572653532025082465631135075241741739284260750831121707766403203100071394376889811422010681858232511846526491625108246460628992 rfl
  have hInt114 : (768702368739280863734785040133666994472872908643609337459841875807996514069358374035083881117521342505670895529678252462868328856582070871946673456441485818013916215043074430567 : Int) * 1099511627776 < ((937054902671 : Int)+1) * 901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372968809303900199927793614047093519980069789709438167758182854898286303429338250729756481704635648448510570955268949145906968740603761817311907297531570049508374891753539371007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogK : Rat) * L2.lo))) = N3.frac (937054902671) 1099511627776 := root129_rdn_cert (937054902671 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937054902673 : Int)-1) * 901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 < (768702368739998587110138718552132508837275814894256280345763966950335508292080686520230416216312369756839971934287185297068949870334563955732573221447640474787608718671262378393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416176387424107797668465380878655961973875435868863338872795994925783383149056377628282860891450348177570758286908985435167983791012841481381082030113659068809341499676681043967 rfl
  have hInt118 : (768702368739998587110138718552132508837275814894256280345763966950335508292080686520230416216312369756839971934287185297068949870334563955732573221447640474787608718671262378393 : Int) * 1099511627776 ≤ (937054902673 : Int) * 901971901879065705141845032016522781940196147561559740411714879980751934564413492471495765965386479570218337358472049217301345630415183827993765530043416576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485795514454957907473379651137866819966320711692696401538918885054968551415357114843212905073936131392647579071563063782133361839402342346612683499929757507190658500323318956032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) / q11EdgeS000G013082P05LogDown)) + ((q11EdgeS000G013082P05LogK : Rat) * L2.hi))) = N3.frac (937054902673) 1099511627776 := root129_rup_cert (937054902673 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G013082P05LogPositive.lo = N3.frac (937054902671) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G013082P05LogPositive.hi = N3.frac (937054902673) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937054902671 : Int) * 1099511627776 = (937054902671 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogK : Rat) * L2.lo))) = q11EdgeS000G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937054902673 : Int) * 1099511627776 = (937054902673 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G013082P05LogY * q11EdgeS000G013082P05LogP6) / ((1 : Rat) - (q11EdgeS000G013082P05LogY ^ 2))))) + ((q11EdgeS000G013082P05LogUp - q11EdgeS000G013082P05LogDown) / q11EdgeS000G013082P05LogDown)) + ((q11EdgeS000G013082P05LogK : Rat) * L2.hi))) = q11EdgeS000G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G013082P05LogValue : QI := ⟨((937054902671 : Rat) / 1099511627776), ((937054902673 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082P05LogValue_exact : logI q11EdgeS000G013082P05LogArgument = q11EdgeS000G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P05LogArgument q11EdgeS000G013082P05LogK q11EdgeS000G013082P05LogPositive q11EdgeS000G013082P05LogValue q11EdgeS000G013082P05LogK_exact q11EdgeS000G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05LogArgument = N3.frac (91617639722754452000206867188232045609) (39070877061609411807904013541006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39070877061609411807904013541006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39070877061609411807904013541006249999 rfl
  have hInt7 : (0 : Int) * 39070877061609411807904013541006250000 < (91617639722754452000206867188232045609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91617639722754452000206867188232045608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P05LogPositive.lo = N3.frac (937054902671) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082P05LogPositive.hi = N3.frac (937054902673) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082P05LogValue.lo = N3.frac (937054902671) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082P05LogValue.hi = N3.frac (937054902673) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937054902671 : Int) * 1099511627776 = (937054902671 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082P05LogPositive.lo = q11EdgeS000G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937054902673 : Int) * 1099511627776 = (937054902673 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082P05LogPositive.hi = q11EdgeS000G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P05AtanMagnitude : Rat := ((9570562983746203853 : Rat) / 148202216250000000)
def q11EdgeS000G013082P05AtanReduced : Rat := ((148202216250000000 : Rat) / 9570562983746203853)
def q11EdgeS000G013082P05AtanRatio : Rat := ((148202216250000000 : Rat) / 9570562983746203853)
def q11EdgeS000G013082P05AtanDown : Rat := ((17026172891 : Rat) / 1099511627776)
def q11EdgeS000G013082P05AtanUp : Rat := ((4256543223 : Rat) / 274877906944)
def q11EdgeS000G013082P05AtanIndex : Nat := 0
theorem q11EdgeS000G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P05AtanArgument = q11EdgeS000G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P05AtanArgument = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt5 : (0 : Int) * 148202216250000000 ≤ (9570562983746203853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9570562983746203853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P05AtanMagnitude = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hInt8 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9570562983746203853 : Int) * 148202216250000000 = (9570562983746203853 : Int) * 148202216250000000 := rfl
  have hBridge11 : q11EdgeS000G013082P05AtanArgument = q11EdgeS000G013082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P05AtanMagnitude = q11EdgeS000G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P05AtanMagnitude = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt5 : (1 : Int) * 148202216250000000 < (9570562983746203853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9422360767496203852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (148202216250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 148202216250000000 * (9570562983746203853 : Int) = (148202216250000000 : Int) * 1 * (9570562983746203853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P05AtanMagnitude) = N3.frac (148202216250000000) (9570562983746203853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P05AtanReduced = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hInt14 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148202216250000000 : Int) * 9570562983746203853 = (148202216250000000 : Int) * 9570562983746203853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P05AtanMagnitude) = q11EdgeS000G013082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P05AtanIndex_exact : atIdx q11EdgeS000G013082P05AtanReduced = q11EdgeS000G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P05AtanReduced = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9570562983746203853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9570562983746203852 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (148202216250000000 : Int) * 8 < (1 : Int) * 9570562983746203853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8384945253746203852 rfl
  have hBridge13 : q11EdgeS000G013082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P05AtanIndex]
theorem q11EdgeS000G013082P05AtanRatio_exact : (q11EdgeS000G013082P05AtanReduced - (q11EdgeS000G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P05AtanReduced * ((q11EdgeS000G013082P05AtanIndex : Rat) / 4)) = q11EdgeS000G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P05AtanReduced = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((148202216250000000 : Int) * 1 - (0 : Int) * 9570562983746203853) * (9570562983746203853 : Int) = (148202216250000000 : Int) * 9570562983746203853 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P05AtanReduced - ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (148202216250000000) (9570562983746203853) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148202216250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9570562983746203853 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P05AtanReduced * ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P05AtanReduced * ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (148202216250000000 : Int) * 1 * (9570562983746203853 : Int) = (148202216250000000 : Int) * 9570562983746203853 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P05AtanReduced - ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P05AtanReduced * ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (148202216250000000) (9570562983746203853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P05AtanRatio = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hInt35 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9570562983746203853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (148202216250000000 : Int) * 9570562983746203853 = (148202216250000000 : Int) * 9570562983746203853 := rfl
  have hBridge38 : ((q11EdgeS000G013082P05AtanReduced - ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P05AtanReduced * ((q11EdgeS000G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P05AtanDown_exact : rdn q11EdgeS000G013082P05AtanRatio = q11EdgeS000G013082P05AtanDown := by
  have hBridge1 : q11EdgeS000G013082P05AtanRatio = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hInt2 : 0 < (9570562983746203853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17026172891 : Int) * 9570562983746203853 ≤ (148202216250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3580568893891650977 rfl
  have hInt4 : (148202216250000000 : Int) * 1099511627776 < ((17026172891 : Int)+1) * 9570562983746203853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5989994089854552875 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P05AtanRatio) = N3.frac (17026172891) 1099511627776 := root129_rdn_cert (17026172891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17026172891 : Int) * 1099511627776 = (17026172891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P05AtanRatio) = q11EdgeS000G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P05AtanUp_exact : rup q11EdgeS000G013082P05AtanRatio = q11EdgeS000G013082P05AtanUp := by
  have hBridge1 : q11EdgeS000G013082P05AtanRatio = N3.frac (148202216250000000) (9570562983746203853) := rfl
  have hInt2 : 0 < (9570562983746203853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17026172892 : Int)-1) * 9570562983746203853 < (148202216250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3580568893891650976 rfl
  have hInt4 : (148202216250000000 : Int) * 1099511627776 ≤ (17026172892 : Int) * 9570562983746203853 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5989994089854552876 rfl
  have hBridge5 : (rup q11EdgeS000G013082P05AtanRatio) = N3.frac (17026172892) 1099511627776 := root129_rup_cert (17026172892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P05AtanUp = N3.frac (4256543223) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17026172892 : Int) * 274877906944 = (4256543223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P05AtanRatio) = q11EdgeS000G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P05AtanH0 : Rat := ((1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G013082P05AtanH1 : Rat := ((352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G013082P05AtanH2 : Rat := ((174887905086944763247166786741182962366772088624057598317272232121031011499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G013082P05AtanH3 : Rat := ((144661682263673630982003617616679667215515666629455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G013082P05AtanH4 : Rat := ((13295575000691092912087007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P05AtanP1 : Rat := ((289890563314223297881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G013082P05AtanP2 : Rat := ((84036538698637706559615874937211659090161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G013082P05AtanP3 : Rat := ((24361399542325610419986059206466724259142741376476881339248841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G013082P05AtanP4 : Rat := ((7062139836447632839154662506008408934149543173385176749158679565960161782327005921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G013082P05AtanP5 : Rat := ((2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G013082P05AtanP6 : Rat := ((593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G013082P05AtanH6_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 6 0 = q11EdgeS000G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P05AtanH5_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 5 1 = q11EdgeS000G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-289890563314223297881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH6)) = q11EdgeS000G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 5 0 q11EdgeS000G013082P05AtanH6 q11EdgeS000G013082P05AtanH5 q11EdgeS000G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5eb0cf47b5d915e3 : q11EdgeS000G013082P05AtanH4 = N3.frac (13295575000691092912087007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanH4_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 4 2 = q11EdgeS000G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH4 = N3.frac (13295575000691092912087007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eb0cf47b5d915e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-289890563314223297881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-289890563314223297881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH5) = N3.frac (-289890563314223297881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-289890563314223297881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295575000691092912087007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH5)) = N3.frac (13295575000691092912087007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295575000691092912087007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295575000691092912087007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH5)) = q11EdgeS000G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 4 1 q11EdgeS000G013082P05AtanH5 q11EdgeS000G013082P05AtanH4 q11EdgeS000G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b94180e32011be9 : q11EdgeS000G013082P05AtanH3 = N3.frac (144661682263673630982003617616679667215515666629455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanH3_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 3 3 = q11EdgeS000G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH3 = N3.frac (144661682263673630982003617616679667215515666629455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b94180e32011be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH4 = N3.frac (13295575000691092912087007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eb0cf47b5d915e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-289890563314223297881 : Int) * (13295575000691092912087007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3854261726536845737311546033193104345950732167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH4) = N3.frac (-3854261726536845737311546033193104345950732167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3854261726536845737311546033193104345950732167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144661682263673630982003617616679667215515666629455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH4)) = N3.frac (144661682263673630982003617616679667215515666629455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144661682263673630982003617616679667215515666629455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144661682263673630982003617616679667215515666629455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH4)) = q11EdgeS000G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 3 2 q11EdgeS000G013082P05AtanH4 q11EdgeS000G013082P05AtanH3 q11EdgeS000G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ecf87d13681e0c5f : q11EdgeS000G013082P05AtanH2 = N3.frac (174887905086944763247166786741182962366772088624057598317272232121031011499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanH2_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 2 4 = q11EdgeS000G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH2 = N3.frac (174887905086944763247166786741182962366772088624057598317272232121031011499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecf87d13681e0c5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH3 = N3.frac (144661682263673630982003617616679667215515666629455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b94180e32011be9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-289890563314223297881 : Int) * (144661682263673630982003617616679667215515666629455 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-5990865223057076315933166473194140029763433325735707353356361387669265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH3) = N3.frac (-5990865223057076315933166473194140029763433325735707353356361387669265) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-5990865223057076315933166473194140029763433325735707353356361387669265 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174887905086944763247166786741182962366772088624057598317272232121031011499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH3)) = N3.frac (174887905086944763247166786741182962366772088624057598317272232121031011499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174887905086944763247166786741182962366772088624057598317272232121031011499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174887905086944763247166786741182962366772088624057598317272232121031011499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH3)) = q11EdgeS000G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 2 3 q11EdgeS000G013082P05AtanH3 q11EdgeS000G013082P05AtanH2 q11EdgeS000G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_320379c29143d4dc : q11EdgeS000G013082P05AtanH1 = N3.frac (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanH1_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 1 5 = q11EdgeS000G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH1 = N3.frac (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_320379c29143d4dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH2 = N3.frac (174887905086944763247166786741182962366772088624057598317272232121031011499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ecf87d13681e0c5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-289890563314223297881 : Int) * (174887905086944763247166786741182962366772088624057598317272232121031011499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-50698353322498835663541987509309974305975708498010191300775682132782041005041087908089013333619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH2) = N3.frac (-50698353322498835663541987509309974305975708498010191300775682132782041005041087908089013333619) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-50698353322498835663541987509309974305975708498010191300775682132782041005041087908089013333619 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH2)) = N3.frac (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH2)) = q11EdgeS000G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 1 4 q11EdgeS000G013082P05AtanH2 q11EdgeS000G013082P05AtanH1 q11EdgeS000G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc56d82f1554d44d : q11EdgeS000G013082P05AtanH0 = N3.frac (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanH0_exact : hsum (-q11EdgeS000G013082P05AtanDown ^ 2) 0 6 = q11EdgeS000G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge8 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (-289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P05AtanH0 = N3.frac (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc56d82f1554d44d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P05AtanH1 = N3.frac (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_320379c29143d4dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-289890563314223297881 : Int) * (352387162573627664759515039530466788935140270480349696849961089608533472712800649665880655331201421 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-102153713063169709044324454714965773592691339688064990056380380545044588832380464714201648766503271682421617824493488901 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH1) = N3.frac (-102153713063169709044324454714965773592691339688064990056380380545044588832380464714201648766503271682421617824493488901) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-102153713063169709044324454714965773592691339688064990056380380545044588832380464714201648766503271682421617824493488901 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH1)) = N3.frac (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P05AtanDown ^ 2)) * q11EdgeS000G013082P05AtanH1)) = q11EdgeS000G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P05AtanDown ^ 2) 0 5 q11EdgeS000G013082P05AtanH1 q11EdgeS000G013082P05AtanH0 q11EdgeS000G013082P05AtanH1_exact hBridge33
theorem q11EdgeS000G013082P05AtanP0_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c0fd0a5e9704ecc7 : q11EdgeS000G013082P05AtanP1 = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP1_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP1 = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0fd0a5e9704ecc7
  have hBridge2 : q11EdgeS000G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP0 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (289890563314223297881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (289890563314223297881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP0 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 0 q11EdgeS000G013082P05AtanP0 q11EdgeS000G013082P05AtanP1 q11EdgeS000G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_be5fc409cf0593b1 : q11EdgeS000G013082P05AtanP2 = N3.frac (84036538698637706559615874937211659090161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP2_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP2 = N3.frac (84036538698637706559615874937211659090161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be5fc409cf0593b1
  have hBridge2 : q11EdgeS000G013082P05AtanP1 = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c0fd0a5e9704ecc7
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (289890563314223297881 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (84036538698637706559615874937211659090161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP1 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (84036538698637706559615874937211659090161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84036538698637706559615874937211659090161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (84036538698637706559615874937211659090161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP1 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 1 q11EdgeS000G013082P05AtanP1 q11EdgeS000G013082P05AtanP2 q11EdgeS000G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2dc2f823e131e719 : q11EdgeS000G013082P05AtanP3 = N3.frac (24361399542325610419986059206466724259142741376476881339248841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP3_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP3 = N3.frac (24361399542325610419986059206466724259142741376476881339248841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2dc2f823e131e719
  have hBridge2 : q11EdgeS000G013082P05AtanP2 = N3.frac (84036538698637706559615874937211659090161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be5fc409cf0593b1
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84036538698637706559615874937211659090161 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (24361399542325610419986059206466724259142741376476881339248841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP2 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (24361399542325610419986059206466724259142741376476881339248841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24361399542325610419986059206466724259142741376476881339248841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (24361399542325610419986059206466724259142741376476881339248841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP2 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 2 q11EdgeS000G013082P05AtanP2 q11EdgeS000G013082P05AtanP3 q11EdgeS000G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_acb87ae19cf3b15a : q11EdgeS000G013082P05AtanP4 = N3.frac (7062139836447632839154662506008408934149543173385176749158679565960161782327005921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP4_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP4 = N3.frac (7062139836447632839154662506008408934149543173385176749158679565960161782327005921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acb87ae19cf3b15a
  have hBridge2 : q11EdgeS000G013082P05AtanP3 = N3.frac (24361399542325610419986059206466724259142741376476881339248841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2dc2f823e131e719
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24361399542325610419986059206466724259142741376476881339248841 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7062139836447632839154662506008408934149543173385176749158679565960161782327005921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP3 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (7062139836447632839154662506008408934149543173385176749158679565960161782327005921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7062139836447632839154662506008408934149543173385176749158679565960161782327005921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7062139836447632839154662506008408934149543173385176749158679565960161782327005921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP3 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 3 q11EdgeS000G013082P05AtanP3 q11EdgeS000G013082P05AtanP4 q11EdgeS000G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_655f3de43c262785 : q11EdgeS000G013082P05AtanP5 = N3.frac (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP5_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP5 = N3.frac (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_655f3de43c262785
  have hBridge2 : q11EdgeS000G013082P05AtanP4 = N3.frac (7062139836447632839154662506008408934149543173385176749158679565960161782327005921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acb87ae19cf3b15a
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7062139836447632839154662506008408934149543173385176749158679565960161782327005921 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP4 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP4 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 4 q11EdgeS000G013082P05AtanP4 q11EdgeS000G013082P05AtanP5 q11EdgeS000G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18a9e0802a27aee5 : q11EdgeS000G013082P05AtanP6 = N3.frac (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanP6_exact : (q11EdgeS000G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P05AtanP6 = N3.frac (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18a9e0802a27aee5
  have hBridge2 : q11EdgeS000G013082P05AtanP5 = N3.frac (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_655f3de43c262785
  have hBridge3 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17026172891 : Int) * (17026172891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (289890563314223297881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P05AtanDown ^ 2) = (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanDown) := pow_two q11EdgeS000G013082P05AtanDown
  have hBridge10 : (q11EdgeS000G013082P05AtanDown ^ 2) = N3.frac (289890563314223297881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2047247695391621073265194712416781825510343229531569121638799820513509920041186900050114185865233753401 : Int) * (289890563314223297881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P05AtanP5 * (q11EdgeS000G013082P05AtanDown ^ 2)) = N3.frac (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P05AtanP5 * (q11EdgeS000G013082P05AtanDown ^ 2)) = q11EdgeS000G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P05AtanDown ^ 2) 5 q11EdgeS000G013082P05AtanP5 q11EdgeS000G013082P05AtanP6 q11EdgeS000G013082P05AtanP5_exact hBridge19
def q11EdgeS000G013082P05AtanSeries : QI := ⟨((26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Rat) / (495 * 2 ^ 520)), ((26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS000G013082P05AtanShifted : QI := ⟨((26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Rat) / (495 * 2 ^ 520)), ((26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS000G013082P05AtanPositive : QI := ⟨((50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Rat) / (9441375732421875 * 2 ^ 520)), ((50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS000G013082P05AtanValue : QI := ⟨((1710084014003 : Rat) / 1099511627776), ((1710084014005 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4b692e637e2cef5c : q11EdgeS000G013082P05AtanSeries.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1df52d19f11214f : q11EdgeS000G013082P05AtanSeries.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanSeries_exact : atser q11EdgeS000G013082P05AtanRatio = q11EdgeS000G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P05AtanRatio q11EdgeS000G013082P05AtanDown q11EdgeS000G013082P05AtanUp q11EdgeS000G013082P05AtanH0 q11EdgeS000G013082P05AtanP6 q11EdgeS000G013082P05AtanSeries
    q11EdgeS000G013082P05AtanDown_exact q11EdgeS000G013082P05AtanUp_exact q11EdgeS000G013082P05AtanH0_exact q11EdgeS000G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05AtanDown = N3.frac (17026172891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082P05AtanUp = N3.frac (4256543223) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G013082P05AtanH0 = N3.frac (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc56d82f1554d44d
  have hBridge7 : q11EdgeS000G013082P05AtanP6 = N3.frac (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18a9e0802a27aee5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17026172891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17026172891 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (17026172891 : Int) * (1278111535939956582170635665686775912019611676110777573861120001107075528309504010876960248224901723289089648508685515732219 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (21761347984895260963070690907353922930420113380144393441004951561747179348392780247649069714811452592203881529507299906004261153075129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) = N3.frac (21761347984895260963070690907353922930420113380144393441004951561747179348392780247649069714811452592203881529507299906004261153075129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17026172891 : Int) * (593477787660822460836743642943210177474565726112868344404936962815010458715370615633702692638001258553214200179618119843281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10104655419681349685462473790196268576232749807940649811759389242844806120061117860920529571346842304802617496014461362808060130695371 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) = N3.frac (10104655419681349685462473790196268576232749807940649811759389242844806120061117860920529571346842304802617496014461362808060130695371) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10104655419681349685462473790196268576232749807940649811759389242844806120061117860920529571346842304802617496014461362808060130695371 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (777281186129334591189421060784328352017903831380049985519953018680369701543162912378502274718987869600201345847266258677543086976567 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat)) = N3.frac (777281186129334591189421060784328352017903831380049985519953018680369701543162912378502274718987869600201345847266258677543086976567) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((21761347984895260963070690907353922930420113380144393441004951561747179348392780247649069714811452592203881529507299906004261153075129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (777281186129334591189421060784328352017903831380049985519953018680369701543162912378502274718987869600201345847266258677543086976567 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) - ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat))) = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((21761347984895260963070690907353922930420113380144393441004951561747179348392780247649069714811452592203881529507299906004261153075129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (777281186129334591189421060784328352017903831380049985519953018680369701543162912378502274718987869600201345847266258677543086976567 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (26307855448558662341449428911083807483997314744164345060596238639949809280340252085121310087275478766098185979077693994167373142816452783071015605075481697369 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) + ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat))) = N3.frac (26307855448558662341449428911083807483997314744164345060596238639949809280340252085121310087275478766098185979077693994167373142816452783071015605075481697369) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4256543223 : Int) * 1099511627776 - (17026172891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G013082P05AtanUp - q11EdgeS000G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((26307855448558662341449428911083807483997314744164345060596238639949809280340252085121310087275478766098185979077693994167373142816452783071015605075481697369 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) + ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P05AtanUp - q11EdgeS000G013082P05AtanDown)) = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P05AtanSeries.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b692e637e2cef5c
  have hBridge52 : q11EdgeS000G013082P05AtanSeries.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1df52d19f11214f
  have hInt53 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) - ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat))) = q11EdgeS000G013082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanH0) + ((q11EdgeS000G013082P05AtanDown * q11EdgeS000G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P05AtanUp - q11EdgeS000G013082P05AtanDown)) = q11EdgeS000G013082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33be4af61fc650f9 : q11EdgeS000G013082P05AtanShifted.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62be4d766020c4c0 : q11EdgeS000G013082P05AtanShifted.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanShifted_exact : atanS q11EdgeS000G013082P05AtanReduced = q11EdgeS000G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P05AtanReduced q11EdgeS000G013082P05AtanRatio q11EdgeS000G013082P05AtanIndex q11EdgeS000G013082P05AtanSeries q11EdgeS000G013082P05AtanShifted
    q11EdgeS000G013082P05AtanIndex_exact q11EdgeS000G013082P05AtanRatio_exact q11EdgeS000G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05AtanSeries.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b692e637e2cef5c
  have hBridge5 : q11EdgeS000G013082P05AtanSeries.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1df52d19f11214f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P05AtanSeries.lo) = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P05AtanSeries.hi) = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P05AtanShifted.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33be4af61fc650f9
  have hBridge17 : q11EdgeS000G013082P05AtanShifted.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62be4d766020c4c0
  have hInt18 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P05AtanSeries.lo) = q11EdgeS000G013082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P05AtanSeries.hi) = q11EdgeS000G013082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db1b43fd9fe52248 : q11EdgeS000G013082P05AtanPositive.lo = N3.frac (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a68e768e5f2a7714 : q11EdgeS000G013082P05AtanPositive.hi = N3.frac (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P05AtanPositive_exact : atanP q11EdgeS000G013082P05AtanMagnitude = q11EdgeS000G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P05AtanMagnitude q11EdgeS000G013082P05AtanReduced q11EdgeS000G013082P05AtanShifted q11EdgeS000G013082P05AtanPositive
    q11EdgeS000G013082P05AtanReduced_exact q11EdgeS000G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05AtanMagnitude = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt7 : (1 : Int) * 148202216250000000 < (9570562983746203853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9422360767496203852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P05AtanShifted.lo = N3.frac (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33be4af61fc650f9
  have hBridge24 : q11EdgeS000G013082P05AtanShifted.hi = N3.frac (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62be4d766020c4c0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (26307855450103927873855845065617698112744932065509901141215399359625091975354811095837094069235030287114614504801808325072469421149699531032263306302095334489 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Int) * 100000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P05AtanShifted.hi) = N3.frac (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (26307855448558662341448659402709539442752037217314168575527740915156743030854587331632816521270951034814931261825722196176468943484063989474924837419374896039 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Int) * 200000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P05AtanShifted.lo) = N3.frac (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P05AtanPositive.lo = N3.frac (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db1b43fd9fe52248
  have hBridge46 : q11EdgeS000G013082P05AtanPositive.hi = N3.frac (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a68e768e5f2a7714
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P05AtanShifted.hi) = q11EdgeS000G013082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P05AtanShifted.lo) = q11EdgeS000G013082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P05AtanValue_exact : atanI q11EdgeS000G013082P05AtanArgument = q11EdgeS000G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P05AtanArgument q11EdgeS000G013082P05AtanMagnitude q11EdgeS000G013082P05AtanPositive q11EdgeS000G013082P05AtanValue
    q11EdgeS000G013082P05AtanMagnitude_exact q11EdgeS000G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05AtanArgument = N3.frac (9570562983746203853) (148202216250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (148202216250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148202216249999999 rfl
  have hInt7 : (0 : Int) * 148202216250000000 ≤ (9570562983746203853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9570562983746203853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P05AtanPositive.lo = N3.frac (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db1b43fd9fe52248
  have hBridge10 : q11EdgeS000G013082P05AtanPositive.hi = N3.frac (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a68e768e5f2a7714
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1710084014003 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18483657909362789857607625087726455474926890805717658189901285826037179733983942350665956743688749725814745261697412249244382487167417073240540636784063476045195041205911552 rfl
  have hInt13 : (50402333914927070293198569500756456562812004635371415110952102968824780365850949421795863967277858658381348175014932549793413263043082469775033570842740983494242873963271627 : Int) * 1099511627776 < ((1710084014003 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13922909108809014655522952910866776132017865450108683225983298718114544850422335742678417170337701429979032911165432453746868352636848317987411786350758923954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P05AtanPositive.lo) = N3.frac (1710084014003) 1099511627776 := root129_rdn_cert (1710084014003 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1710084014005 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18483658087535913881779331559359942939180785577101365480109469209240708500491723134592149815484162863472894805836487544714988166722753864753511810696922277207455529869246463 rfl
  have hInt17 : (50402333914956543894366293590709302864697285188942333321402439131933523831057589136894176101780625813395412025385237346788202475518145662207022800598759999477215216645351989 : Int) * 1099511627776 ≤ (1710084014005 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13922908930635890631351246439233288667763970678724975935775115334911016083914554958752224098542288292320883367026357158276262673081511526474440612437900122792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS000G013082P05AtanPositive.hi) = N3.frac (1710084014005) 1099511627776 := root129_rup_cert (1710084014005 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P05AtanValue.lo = N3.frac (1710084014003) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P05AtanValue.hi = N3.frac (1710084014005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710084014003 : Int) * 1099511627776 = (1710084014003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P05AtanPositive.lo) = q11EdgeS000G013082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710084014005 : Int) * 1099511627776 = (1710084014005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P05AtanPositive.hi) = q11EdgeS000G013082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P05 : EV := ⟨⟨((-231392612397 : Rat) / 274877906944), ((-925570449585 : Rat) / 1099511627776)⟩, ⟨((937054902671 : Rat) / 2199023255552), ((937054902673 : Rat) / 2199023255552)⟩, ⟨((1710084014003 : Rat) / 1099511627776), ((1710084014005 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P05AtU_exact : edge q11EdgeS000G013082P05U q11EdgeS000G013082Y = q11EdgeS000G013082P05 := by
  refine q11Edge082_exact q11EdgeS000G013082P05U q11EdgeS000G013082Y q11EdgeS000G013082P05LogArgument q11EdgeS000G013082P05AtanArgument q11EdgeS000G013082P05LogValue q11EdgeS000G013082P05AtanValue q11EdgeS000G013082P05
    q11EdgeS000G013082P05LogArgument_exact q11EdgeS000G013082P05AtanArgument_exact q11EdgeS000G013082P05LogValue_exact q11EdgeS000G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P05U = N3.frac (9570562983746203853) (6250670129002922500) := rfl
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
  have hInt18 : (0 : Int) * 6250670129002922500 ≤ (9570562983746203853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9570562983746203853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P05LogValue.lo = N3.frac (937054902671) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082P05LogValue.hi = N3.frac (937054902673) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937054902671 : Int) * (2199023255552 : Int) = (937054902671 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) = N3.frac (937054902671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937054902673 : Int) * (2199023255552 : Int) = (937054902673 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) = N3.frac (937054902673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P05AtanValue.lo = N3.frac (1710084014003) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P05AtanValue.hi = N3.frac (1710084014005) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937054902671 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261968352881 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261968352881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9570562983746203853 : Int) * (-1261968352881 : Int) * (13745368976461646451672350720000 : Int) = (-12077747604742065651306865850493 : Int) * 6250670129002922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12077747604742065651306865850493) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1710084014003 : Int) * (85908556102885290322952192 : Int) = (3167978010611757926859375 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.lo) = N3.frac (3167978010611757926859375) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12077747604742065651306865850493 : Int) * 85908556102885290322952192 + (3167978010611757926859375 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (-11570871123044184383009365850493 : Int) * 13745368976461646451672350720000 * 85908556102885290322952192 := rfl
  have hBridge57 : ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.lo)) = N3.frac (-11570871123044184383009365850493) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937054902673 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261968352879 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261968352879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6250670129002922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9570562983746203853 : Int) * (-1261968352879 : Int) * (13745368976461646451672350720000 : Int) = (-12077747604722924525339373442787 : Int) * 6250670129002922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (-12077747604722924525339373442787) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2321852867645548387106816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1710084014005 : Int) * (2321852867645548387106816 : Int) = (85621027313931431953125 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.hi) = N3.frac (85621027313931431953125) (2321852867645548387106816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2321852867645548387106816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13745368976461646451672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12077747604722924525339373442787 : Int) * 2321852867645548387106816 + (85621027313931431953125 : Int) * 13745368976461646451672350720000) * (13745368976461646451672350720000 : Int) = (-11570871123024450448176873442787 : Int) * 13745368976461646451672350720000 * 2321852867645548387106816 := rfl
  have hBridge77 : ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.hi)) = N3.frac (-11570871123024450448176873442787) (13745368976461646451672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-925570449588 : Int) * 13745368976461646451672350720000 ≤ (-11570871123044184383009365850493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11929140380176486650150421266432 rfl
  have hInt80 : (-11570871123044184383009365850493 : Int) * 1099511627776 < ((-925570449588 : Int)+1) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1816228596285159801521929453567 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.lo))) = N3.frac (-925570449588) 1099511627776 := root129_rdn_cert (-925570449588 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13745368976461646451672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-925570449585 : Int)-1) * 13745368976461646451672350720000 < (-11570871123024450448176873442787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6136093237352426838791225868287 rfl
  have hInt84 : (-11570871123024450448176873442787 : Int) * 1099511627776 ≤ (-925570449585 : Int) * 13745368976461646451672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7609275739109219612881124851712 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.hi))) = N3.frac (-925570449585) 1099511627776 := root129_rup_cert (-925570449585 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P05.g.lo = N3.frac (-231392612397) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-925570449588 : Int) * 274877906944 = (-231392612397 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.lo))) = q11EdgeS000G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P05.g.hi = N3.frac (-925570449585) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-925570449585 : Int) * 1099511627776 = (-925570449585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P05AtanValue.hi))) = q11EdgeS000G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P05.l.lo = N3.frac (937054902671) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937054902671 : Int) * 2199023255552 = (937054902671 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.lo) = q11EdgeS000G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P05.l.hi = N3.frac (937054902673) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937054902673 : Int) * 2199023255552 = (937054902673 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P05LogValue.hi) = q11EdgeS000G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P05.a.lo = N3.frac (1710084014003) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710084014003 : Int) * 1099511627776 = (1710084014003 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P05AtanValue.lo = q11EdgeS000G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P05.a.hi = N3.frac (1710084014005) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710084014005 : Int) * 1099511627776 = (1710084014005 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P05AtanValue.hi = q11EdgeS000G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P05_exact : edge (q11EdgeS000G013082X - pinnedEdge 5) q11EdgeS000G013082Y = q11EdgeS000G013082P05 := by
  rw [q11EdgeS000G013082P05U_exact]
  exact q11EdgeS000G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
