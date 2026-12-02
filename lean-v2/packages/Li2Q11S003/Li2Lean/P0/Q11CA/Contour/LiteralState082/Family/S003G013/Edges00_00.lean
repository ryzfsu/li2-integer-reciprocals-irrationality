/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082P00U : Rat := ((2688819736243985794239 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082P00LogArgument : Rat := ((7339171773799391777892070669598435645589121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082P00AtanArgument : Rat := ((2688819736243985794239 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082P00U_exact : q11EdgeS003G013082X - pinnedEdge 0 = q11EdgeS003G013082P00U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (8 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (2688819736243985794239 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 0) = N3.frac (2688819736243985794239) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P00U = N3.frac (2688819736243985794239) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2688819736243985794239 : Int) * 1266692313233418805000 = (2688819736243985794239 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 0) = q11EdgeS003G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P00LogArgument_exact : q11EdgeS003G013082P00U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P00LogArgument := by
  have hBridge1 : q11EdgeS003G013082P00U = N3.frac (2688819736243985794239) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2688819736243985794239 : Int) * (2688819736243985794239 : Int) * (1604509416404629581060776268527628025000000 : Int) = (7229751574015177333766445669598435645589121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082P00U * q11EdgeS003G013082P00U) = N3.frac (7229751574015177333766445669598435645589121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00U ^ 2) = (q11EdgeS003G013082P00U * q11EdgeS003G013082P00U) := pow_two q11EdgeS003G013082P00U
  have hBridge8 : (q11EdgeS003G013082P00U ^ 2) = N3.frac (7229751574015177333766445669598435645589121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7229751574015177333766445669598435645589121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P00U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P00LogArgument = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 = (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P00U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P00AtanArgument_exact : q11EdgeS003G013082P00U / q11EdgeS003G013082Y = q11EdgeS003G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P00U = N3.frac (2688819736243985794239) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2688819736243985794239 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (2688819736243985794239 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P00U / q11EdgeS003G013082Y) = N3.frac (2688819736243985794239) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P00AtanArgument = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2688819736243985794239 : Int) * 330787242475000000000 = (2688819736243985794239 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P00U / q11EdgeS003G013082Y) = q11EdgeS003G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P00LogK : Int := 2
def q11EdgeS003G013082P00LogDown : Rat := ((157164563453 : Rat) / 137438953472)
def q11EdgeS003G013082P00LogUp : Rat := ((1257316507625 : Rat) / 1099511627776)
def q11EdgeS003G013082P00LogY : Rat := ((19725609981 : Rat) / 294603516925)
theorem q11EdgeS003G013082P00LogK_exact : logRed q11EdgeS003G013082P00LogArgument = q11EdgeS003G013082P00LogK := by
  have hBridge1 : q11EdgeS003G013082P00LogArgument = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-237777413906675443528456199075224693582719 : Int) * 7339171773799391777892070669598435645589121 + (1087615483429986916104360244495324034270356 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P00LogArgument.num = (7339171773799391777892070669598435645589121 : Int) ∧ q11EdgeS003G013082P00LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-237777413906675443528456199075224693582719) (1087615483429986916104360244495324034270356) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7339171773799391777892070669598435645589121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7339171773799391777892070669598435645589121 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7339171773799391777892070669598435645589121 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7339171773799391777892070669598435645589121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P00LogArgument / pow2z (2 : Int)) = N3.frac (7339171773799391777892070669598435645589121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6418037665618518324243105074110512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6418037665618518324243105074110512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7339171773799391777892070669598435645589121 : Int) * 3 ≤ (4 : Int) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3654635341075897963296208287646741463232637 rfl
  have hBridge42 : (q11EdgeS003G013082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6418037665618518324243105074110512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6418037665618518324243105074110512099999999 rfl
  have hInt45 : (2 : Int) * 6418037665618518324243105074110512100000000 ≤ (7339171773799391777892070669598435645589121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9181439990161138685190001860574282736767363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7339171773799391777892070669598435645589121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G013082P00LogDown_exact : rdn (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK) = q11EdgeS003G013082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogArgument = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7339171773799391777892070669598435645589121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK) = N3.frac (7339171773799391777892070669598435645589121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1257316507624 : Int) * 6418037665618518324243105074110512100000000 ≤ (7339171773799391777892070669598435645589121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3077564490071547031099481146681614787024896 rfl
  have hInt18 : (7339171773799391777892070669598435645589121 : Int) * 1099511627776 < ((1257316507624 : Int)+1) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3340473175546971293143623927428897312975103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK)) = N3.frac (1257316507624) 1099511627776 := root129_rdn_cert (1257316507624 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P00LogDown = N3.frac (157164563453) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257316507624 : Int) * 137438953472 = (157164563453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK)) = q11EdgeS003G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P00LogUp_exact : rup (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK) = q11EdgeS003G013082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogArgument = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7339171773799391777892070669598435645589121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (7339171773799391777892070669598435645589121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK) = N3.frac (7339171773799391777892070669598435645589121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1257316507625 : Int)-1) * 6418037665618518324243105074110512100000000 < (7339171773799391777892070669598435645589121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3077564490071547031099481146681614787024895 rfl
  have hInt18 : (7339171773799391777892070669598435645589121 : Int) * 1099511627776 ≤ (1257316507625 : Int) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3340473175546971293143623927428897312975104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK)) = N3.frac (1257316507625) 1099511627776 := root129_rup_cert (1257316507625 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P00LogUp = N3.frac (1257316507625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1257316507625 : Int) * 1099511627776 = (1257316507625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P00LogArgument / pow2z q11EdgeS003G013082P00LogK)) = q11EdgeS003G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P00LogY_exact : logCoordinate q11EdgeS003G013082P00LogDown = q11EdgeS003G013082P00LogY := by
  have hBridge1 : q11EdgeS003G013082P00LogDown = N3.frac (157164563453) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((157164563453 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (19725609981 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P00LogDown - (1 : Rat)) = N3.frac (19725609981) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((157164563453 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (294603516925 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P00LogDown + (1 : Rat)) = N3.frac (294603516925) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19725609981 : Int) * 137438953472 * (294603516925 : Int) = (19725609981 : Int) * 137438953472 * (294603516925 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P00LogDown - (1 : Rat)) / (q11EdgeS003G013082P00LogDown + (1 : Rat))) = N3.frac (19725609981) (294603516925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P00LogDown = ((q11EdgeS003G013082P00LogDown - (1 : Rat)) / (q11EdgeS003G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P00LogDown = N3.frac (19725609981) (294603516925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt23 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19725609981 : Int) * 294603516925 = (19725609981 : Int) * 294603516925 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P00LogDown = q11EdgeS003G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P00LogH0 : Rat := ((4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516 : Rat) / 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625)
def q11EdgeS003G013082P00LogH1 : Rat := ((56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193 : Rat) / 170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875)
def q11EdgeS003G013082P00LogH2 : Rat := ((131174951646184084946405713063777686942774351165878808989181804627296 : Rat) / 653773875540490563677152800751568213567082682883382413726877197265625)
def q11EdgeS003G013082P00LogH3 : Rat := ((7559080227575343581648453264702597169351587477 : Rat) / 52729025888822221747234533383447620181908984375)
def q11EdgeS003G013082P00LogH4 : Rat := ((87109586475679010672284 : Rat) / 781121089661208853100625)
def q11EdgeS003G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P00LogP1 : Rat := ((389099689122526820361 : Rat) / 86791232184578761455625)
def q11EdgeS003G013082P00LogP2 : Rat := ((151398568075247016408260757165776764170321 : Rat) / 7532717984117460249604933340492517168844140625)
def q11EdgeS003G013082P00LogP3 : Rat := ((58909135771674327836100578354264445611795217210693782374705881 : Rat) / 653773875540490563677152800751568213567082682883382413726877197265625)
def q11EdgeS003G013082P00LogP4 : Rat := ((22921526415235205066628477489333745026048098494134085518125392324776224471497243041 : Rat) / 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625)
def q11EdgeS003G013082P00LogP5 : Rat := ((8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801 : Rat) / 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625)
def q11EdgeS003G013082P00LogP6 : Rat := ((3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161 : Rat) / 427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625)
theorem q11EdgeS003G013082P00LogH6_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 6 0 = q11EdgeS003G013082P00LogH6 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P00LogH5_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 5 1 = q11EdgeS003G013082P00LogH5 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86791232184578761455625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH6)) = q11EdgeS003G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 5 0 q11EdgeS003G013082P00LogH6 q11EdgeS003G013082P00LogH5 q11EdgeS003G013082P00LogH6_exact hBridge32
theorem q11EdgeS003G013082P00LogH4_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 4 2 = q11EdgeS003G013082P00LogH4 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH4 = N3.frac (87109586475679010672284) (781121089661208853100625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (1 : Int) * (86791232184578761455625 : Int) = (35372699011138801851 : Int) * 86791232184578761455625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH5) = N3.frac (35372699011138801851) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (781121089661208853100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86791232184578761455625 + (35372699011138801851 : Int) * 9) * (781121089661208853100625 : Int) = (87109586475679010672284 : Int) * 9 * 86791232184578761455625 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH5)) = N3.frac (87109586475679010672284) (781121089661208853100625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (781121089661208853100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (781121089661208853100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87109586475679010672284 : Int) * 781121089661208853100625 = (87109586475679010672284 : Int) * 781121089661208853100625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH5)) = q11EdgeS003G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 4 1 q11EdgeS003G013082P00LogH5 q11EdgeS003G013082P00LogH4 q11EdgeS003G013082P00LogH5_exact hBridge32
theorem q11EdgeS003G013082P00LogH3_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 3 3 = q11EdgeS003G013082P00LogH3 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH3 = N3.frac (7559080227575343581648453264702597169351587477) (52729025888822221747234533383447620181908984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH4 = N3.frac (87109586475679010672284) (781121089661208853100625) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (781121089661208853100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (87109586475679010672284 : Int) * (7532717984117460249604933340492517168844140625 : Int) = (3766034779697618863359989172868571501063836 : Int) * 86791232184578761455625 * 781121089661208853100625 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH4) = N3.frac (3766034779697618863359989172868571501063836) (7532717984117460249604933340492517168844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52729025888822221747234533383447620181908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7532717984117460249604933340492517168844140625 + (3766034779697618863359989172868571501063836 : Int) * 7) * (52729025888822221747234533383447620181908984375 : Int) = (7559080227575343581648453264702597169351587477 : Int) * 7 * 7532717984117460249604933340492517168844140625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH4)) = N3.frac (7559080227575343581648453264702597169351587477) (52729025888822221747234533383447620181908984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52729025888822221747234533383447620181908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52729025888822221747234533383447620181908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7559080227575343581648453264702597169351587477 : Int) * 52729025888822221747234533383447620181908984375 = (7559080227575343581648453264702597169351587477 : Int) * 52729025888822221747234533383447620181908984375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH4)) = q11EdgeS003G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 3 2 q11EdgeS003G013082P00LogH4 q11EdgeS003G013082P00LogH3 q11EdgeS003G013082P00LogH4_exact hBridge32
theorem q11EdgeS003G013082P00LogH2_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 2 4 = q11EdgeS003G013082P00LogH2 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH2 = N3.frac (131174951646184084946405713063777686942774351165878808989181804627296) (653773875540490563677152800751568213567082682883382413726877197265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH3 = N3.frac (7559080227575343581648453264702597169351587477) (52729025888822221747234533383447620181908984375) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52729025888822221747234533383447620181908984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (7559080227575343581648453264702597169351587477 : Int) * (653773875540490563677152800751568213567082682883382413726877197265625 : Int) = (420176538085972210975152913464044229357814589202326243806365174171 : Int) * 86791232184578761455625 * 52729025888822221747234533383447620181908984375 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH3) = N3.frac (420176538085972210975152913464044229357814589202326243806365174171) (653773875540490563677152800751568213567082682883382413726877197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 + (420176538085972210975152913464044229357814589202326243806365174171 : Int) * 5) * (653773875540490563677152800751568213567082682883382413726877197265625 : Int) = (131174951646184084946405713063777686942774351165878808989181804627296 : Int) * 5 * 653773875540490563677152800751568213567082682883382413726877197265625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH3)) = N3.frac (131174951646184084946405713063777686942774351165878808989181804627296) (653773875540490563677152800751568213567082682883382413726877197265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131174951646184084946405713063777686942774351165878808989181804627296 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 = (131174951646184084946405713063777686942774351165878808989181804627296 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH3)) = q11EdgeS003G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 2 3 q11EdgeS003G013082P00LogH3 q11EdgeS003G013082P00LogH2 q11EdgeS003G013082P00LogH3_exact hBridge32
theorem q11EdgeS003G013082P00LogH1_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 1 5 = q11EdgeS003G013082P00LogH1 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH1 = N3.frac (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193) (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH2 = N3.frac (131174951646184084946405713063777686942774351165878808989181804627296) (653773875540490563677152800751568213567082682883382413726877197265625) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (131174951646184084946405713063777686942774351165878808989181804627296 : Int) * (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) = (51040132906192715225610903228304552271762460419897640201641008286653745478882495549173856 : Int) * 86791232184578761455625 * 653773875540490563677152800751568213567082682883382413726877197265625 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH2) = N3.frac (51040132906192715225610903228304552271762460419897640201641008286653745478882495549173856) (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 + (51040132906192715225610903228304552271762460419897640201641008286653745478882495549173856 : Int) * 3) * (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 : Int) = (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193 : Int) * 3 * 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH2)) = N3.frac (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193) (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193 : Int) * 170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 = (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193 : Int) * 170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH2)) = q11EdgeS003G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 1 4 q11EdgeS003G013082P00LogH2 q11EdgeS003G013082P00LogH1 q11EdgeS003G013082P00LogH2_exact hBridge32
theorem q11EdgeS003G013082P00LogH0_exact : hsum (q11EdgeS003G013082P00LogY ^ 2) 0 6 = q11EdgeS003G013082P00LogH0 := by
  have hBridge1 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt2 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge6 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge8 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P00LogH0 = N3.frac (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P00LogH1 = N3.frac (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193) (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875) := rfl
  have hInt19 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (389099689122526820361 : Int) * (56894960626965192270899050158020525890148582584202544232766987291888083961186720881422912193 : Int) * (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) = (7379270497530186648872785404285820348716857095465670423957245552796000971329327433973423885862453573780395853891 : Int) * 86791232184578761455625 * 170225520684739842375666652345006836699999885608828553936486192801084368174250220184326171875 := rfl
  have hBridge23 : ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH1) = N3.frac (7379270497530186648872785404285820348716857095465670423957245552796000971329327433973423885862453573780395853891) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 + (7379270497530186648872785404285820348716857095465670423957245552796000971329327433973423885862453573780395853891 : Int) * 1) * (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) = (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516 : Int) * 1 * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH1)) = N3.frac (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 = (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P00LogY ^ 2) * q11EdgeS003G013082P00LogH1)) = q11EdgeS003G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 0 5 q11EdgeS003G013082P00LogH1 q11EdgeS003G013082P00LogH0 q11EdgeS003G013082P00LogH1_exact hBridge32
theorem q11EdgeS003G013082P00LogP0_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P00LogP0 := by
  have hBridge1 : q11EdgeS003G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P00LogP1_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P00LogP1 := by
  have hBridge1 : q11EdgeS003G013082P00LogP1 = N3.frac (389099689122526820361) (86791232184578761455625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (389099689122526820361 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 1 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP0 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (389099689122526820361 : Int) * 86791232184578761455625 = (389099689122526820361 : Int) * 86791232184578761455625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP0 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 0 q11EdgeS003G013082P00LogP0 q11EdgeS003G013082P00LogP1 q11EdgeS003G013082P00LogP0_exact hBridge19
theorem q11EdgeS003G013082P00LogP2_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P00LogP2 := by
  have hBridge1 : q11EdgeS003G013082P00LogP2 = N3.frac (151398568075247016408260757165776764170321) (7532717984117460249604933340492517168844140625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP1 = N3.frac (389099689122526820361) (86791232184578761455625) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389099689122526820361 : Int) * (389099689122526820361 : Int) * (7532717984117460249604933340492517168844140625 : Int) = (151398568075247016408260757165776764170321 : Int) * 86791232184578761455625 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP1 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (151398568075247016408260757165776764170321) (7532717984117460249604933340492517168844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151398568075247016408260757165776764170321 : Int) * 7532717984117460249604933340492517168844140625 = (151398568075247016408260757165776764170321 : Int) * 7532717984117460249604933340492517168844140625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP1 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 1 q11EdgeS003G013082P00LogP1 q11EdgeS003G013082P00LogP2 q11EdgeS003G013082P00LogP1_exact hBridge19
theorem q11EdgeS003G013082P00LogP3_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P00LogP3 := by
  have hBridge1 : q11EdgeS003G013082P00LogP3 = N3.frac (58909135771674327836100578354264445611795217210693782374705881) (653773875540490563677152800751568213567082682883382413726877197265625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP2 = N3.frac (151398568075247016408260757165776764170321) (7532717984117460249604933340492517168844140625) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (7532717984117460249604933340492517168844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151398568075247016408260757165776764170321 : Int) * (389099689122526820361 : Int) * (653773875540490563677152800751568213567082682883382413726877197265625 : Int) = (58909135771674327836100578354264445611795217210693782374705881 : Int) * 7532717984117460249604933340492517168844140625 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP2 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (58909135771674327836100578354264445611795217210693782374705881) (653773875540490563677152800751568213567082682883382413726877197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58909135771674327836100578354264445611795217210693782374705881 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 = (58909135771674327836100578354264445611795217210693782374705881 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP2 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 2 q11EdgeS003G013082P00LogP2 q11EdgeS003G013082P00LogP3 q11EdgeS003G013082P00LogP2_exact hBridge19
theorem q11EdgeS003G013082P00LogP4_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P00LogP4 := by
  have hBridge1 : q11EdgeS003G013082P00LogP4 = N3.frac (22921526415235205066628477489333745026048098494134085518125392324776224471497243041) (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP3 = N3.frac (58909135771674327836100578354264445611795217210693782374705881) (653773875540490563677152800751568213567082682883382413726877197265625) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (653773875540490563677152800751568213567082682883382413726877197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58909135771674327836100578354264445611795217210693782374705881 : Int) * (389099689122526820361 : Int) * (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) = (22921526415235205066628477489333745026048098494134085518125392324776224471497243041 : Int) * 653773875540490563677152800751568213567082682883382413726877197265625 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP3 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (22921526415235205066628477489333745026048098494134085518125392324776224471497243041) (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22921526415235205066628477489333745026048098494134085518125392324776224471497243041 : Int) * 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 = (22921526415235205066628477489333745026048098494134085518125392324776224471497243041 : Int) * 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP3 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 3 q11EdgeS003G013082P00LogP3 q11EdgeS003G013082P00LogP4 q11EdgeS003G013082P00LogP3_exact hBridge19
theorem q11EdgeS003G013082P00LogP5_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P00LogP5 := by
  have hBridge1 : q11EdgeS003G013082P00LogP5 = N3.frac (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP4 = N3.frac (22921526415235205066628477489333745026048098494134085518125392324776224471497243041) (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22921526415235205066628477489333745026048098494134085518125392324776224471497243041 : Int) * (389099689122526820361 : Int) * (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) = (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801 : Int) * 56741840228246614125222217448335612233333295202942851312162064267028122724750073394775390625 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP4 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 = (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP4 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 4 q11EdgeS003G013082P00LogP4 q11EdgeS003G013082P00LogP5 q11EdgeS003G013082P00LogP4_exact hBridge19
theorem q11EdgeS003G013082P00LogP6_exact : (q11EdgeS003G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P00LogP6 := by
  have hBridge1 : q11EdgeS003G013082P00LogP6 = N3.frac (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161) (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625) := rfl
  have hBridge2 : q11EdgeS003G013082P00LogP5 = N3.frac (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := rfl
  have hBridge3 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hInt4 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge8 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge10 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge9.trans hBridge8
  have hInt11 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8918758802381804902755805134405045504103140093490913629338395725099777491304271256953469111791364357801 : Int) * (389099689122526820361 : Int) * (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 : Int) = (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161 : Int) * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 * 86791232184578761455625 := rfl
  have hBridge15 : (q11EdgeS003G013082P00LogP5 * (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161) (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161 : Int) * 427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 = (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161 : Int) * 427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 := rfl
  have hBridge19 : (q11EdgeS003G013082P00LogP5 * (q11EdgeS003G013082P00LogY ^ 2)) = q11EdgeS003G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00LogY ^ 2) 5 q11EdgeS003G013082P00LogP5 q11EdgeS003G013082P00LogP6 q11EdgeS003G013082P00LogP5_exact hBridge19
def q11EdgeS003G013082P00LogPositive : QI := ⟨((835853109227 : Rat) / 549755813888), ((1671706218455 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P00LogPositive_exact : logPos q11EdgeS003G013082P00LogArgument q11EdgeS003G013082P00LogK = q11EdgeS003G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P00LogArgument q11EdgeS003G013082P00LogK q11EdgeS003G013082P00LogDown q11EdgeS003G013082P00LogUp q11EdgeS003G013082P00LogY q11EdgeS003G013082P00LogH0 q11EdgeS003G013082P00LogP6 q11EdgeS003G013082P00LogPositive
    q11EdgeS003G013082P00LogDown_exact q11EdgeS003G013082P00LogUp_exact q11EdgeS003G013082P00LogY_exact q11EdgeS003G013082P00LogH0_exact q11EdgeS003G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00LogDown = N3.frac (157164563453) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G013082P00LogUp = N3.frac (1257316507625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P00LogY = N3.frac (19725609981) (294603516925) := rfl
  have hBridge7 : q11EdgeS003G013082P00LogH0 = N3.frac (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516) (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625) := rfl
  have hBridge8 : q11EdgeS003G013082P00LogP6 = N3.frac (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161) (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (157164563453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157164563452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (294603516925 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294603516924 rfl
  have hInt15 : (0 : Int) * 294603516925 ≤ (19725609981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19725609981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G013082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19725609981 : Int) * (4932073500327553618448229503190709262644726657481581613818237062798278433613849665811952937841820118921833374369516 : Int) * (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) = (97288158265086798425375061619917325977693970611835454605199104525757844859710398867773773339794879537011123368282234391739196 : Int) * 294603516925 * 4924694229830023431799356717786423442296009800386115943394279817245482432642520338377979513955957665348052978515625 := rfl
  have hBridge21 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0) = N3.frac (97288158265086798425375061619917325977693970611835454605199104525757844859710398867773773339794879537011123368282234391739196) (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (97288158265086798425375061619917325977693970611835454605199104525757844859710398867773773339794879537011123368282234391739196 : Int) * (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) = (194576316530173596850750123239834651955387941223670909210398209051515689719420797735547546679589759074022246736564468783478392 : Int) * 1 * 1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) = N3.frac (194576316530173596850750123239834651955387941223670909210398209051515689719420797735547546679589759074022246736564468783478392) (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125919517793007428406890941731520850408493340824730619877093756426364052132325994167199629353004005821823410248283175087925643822129070758819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19725609981 : Int) * (3470286277365559904543481928996516015230548505394021552152608972042965068124922925930343602761879486502276551468381255986161 : Int) * (125919517793007428406890941731520850408493340824730619877093756426364052132325994167199629353004005821823410248283175087925643822129070758819580078125 : Int) = (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 294603516925 * 427420280339232845724422920452957693110178205401376743517277874826456646626897677749777017034855297058241017291220088810980319976806640625 := rfl
  have hBridge31 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) = N3.frac (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941) (125919517793007428406890941731520850408493340824730619877093756426364052132325994167199629353004005821823410248283175087925643822129070758819580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (294603516925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (19725609981 : Int) * (19725609981 : Int) * (86791232184578761455625 : Int) = (389099689122526820361 : Int) * 294603516925 * 294603516925 := rfl
  have hBridge36 : (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) = N3.frac (389099689122526820361) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G013082P00LogY ^ 2) = (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogY) := pow_two q11EdgeS003G013082P00LogY
  have hBridge38 : (q11EdgeS003G013082P00LogY ^ 2) = N3.frac (389099689122526820361) (86791232184578761455625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 86791232184578761455625 - (389099689122526820361 : Int) * 1) * (86791232184578761455625 : Int) = (86402132495456234635264 : Int) * 1 * 86791232184578761455625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2)) = N3.frac (86402132495456234635264) (86791232184578761455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (125919517793007428406890941731520850408493340824730619877093756426364052132325994167199629353004005821823410248283175087925643822129070758819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86791232184578761455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (125354999419497998644411430622129348796486377094655327316401195592378754019975260616842951765286219979510352306253171781755207680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86402132495456234635264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 86791232184578761455625 * (125354999419497998644411430622129348796486377094655327316401195592378754019975260616842951765286219979510352306253171781755207680000000000000000000000 : Int) = (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 125919517793007428406890941731520850408493340824730619877093756426364052132325994167199629353004005821823410248283175087925643822129070758819580078125 * (86402132495456234635264 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))) = N3.frac (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941) (125354999419497998644411430622129348796486377094655327316401195592378754019975260616842951765286219979510352306253171781755207680000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (125354999419497998644411430622129348796486377094655327316401195592378754019975260616842951765286219979510352306253171781755207680000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) = (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 1 * 125354999419497998644411430622129348796486377094655327316401195592378754019975260616842951765286219979510352306253171781755207680000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2)))) = N3.frac (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941) (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G013082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G013082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G013082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1257316507625 : Int) * 137438953472 - (157164563453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1257316507624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (157164563453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1257316507624 : Int) = (1 : Int) * 1099511627776 * (157164563453 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) / q11EdgeS003G013082P00LogDown) = N3.frac (1) (1257316507624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((194576316530173596850750123239834651955387941223670909210398209051515689719420797735547546679589759074022246736564468783478392 : Int) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 - (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125) * (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) = (8405904340658876664112561897234949894516997262772086306763259523699403223810186991483735581542539976613264262328090115067212031669191115048253134803 : Int) * 1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) = N3.frac (8405904340658876664112561897234949894516997262772086306763259523699403223810186991483735581542539976613264262328090115067212031669191115048253134803) (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8405904340658876664112561897234949894516997262772086306763259523699403223810186991483735581542539976613264262328090115067212031669191115048253134803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000) * (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) = (95295368757377495377048830026486758685597770473594300492795834748334845789552960584585468005310046156179321550207224123926021502648106474776947857363 : Int) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogK : Rat) * L2.lo)) = N3.frac (95295368757377495377048830026486758685597770473594300492795834748334845789552960584585468005310046156179321550207224123926021502648106474776947857363) (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((194576316530173596850750123239834651955387941223670909210398209051515689719420797735547546679589759074022246736564468783478392 : Int) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 + (68453513629729422838716314387106809624258055614104943866870615574120861708639324622587309481399229165268461122866961508993933419472941 : Int) * 1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125) * (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) = (1681180868131802714227964271216125465429154295278266964574897546717427393008267046641430572038357030246445412157284130397891553118441820583018416137 : Int) * 1450832239888179147963248370012505047117669284088016979864769056088065390724790912981993814787027247767948611671924591064453125 * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) = N3.frac (1681180868131802714227964271216125465429154295278266964574897546717427393008267046641430572038357030246445412157284130397891553118441820583018416137) (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1257316507624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1681180868131802714227964271216125465429154295278266964574897546717427393008267046641430572038357030246445412157284130397891553118441820583018416137 : Int) * 1257316507624 + (1 : Int) * 12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000) * (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) = (1681180868141772757463647721036111540243760721339715490397140372499846390765852695519946473970670062680660713332042895652514785118441820583018416137 : Int) * 12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 * 1257316507624 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) / q11EdgeS003G013082P00LogDown)) = N3.frac (1681180868141772757463647721036111540243760721339715490397140372499846390765852695519946473970670062680660713332042895652514785118441820583018416137) (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1681180868141772757463647721036111540243760721339715490397140372499846390765852695519946473970670062680660713332042895652514785118441820583018416137 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000) * (2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000 : Int) = (3811814750297099300015194469354074579637759529925716839472590538569173193875537530651753741905633270143448152252185388284035749955095105377021680437 : Int) * 12535499941949799864441143062212934879648637709465532731640119559237875401997526061684295176528621997951035230625317178175520768000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) / q11EdgeS003G013082P00LogDown)) + ((q11EdgeS003G013082P00LogK : Rat) * L2.hi)) = N3.frac (3811814750297099300015194469354074579637759529925716839472590538569173193875537530651753741905633270143448152252185388284035749955095105377021680437) (2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1671706218454 : Int) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 ≤ (95295368757377495377048830026486758685597770473594300492795834748334845789552960584585468005310046156179321550207224123926021502648106474776947857363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2122096493748520532786093999802073501649538956701897344399946960768775509713302938341365294801550403776958201725639453087781246167025170267596914688 rfl
  have hInt114 : (95295368757377495377048830026486758685597770473594300492795834748334845789552960584585468005310046156179321550207224123926021502648106474776947857363 : Int) * 1099511627776 < ((1671706218454 : Int)+1) * 62677499709748999322205715311064674398243188547327663658200597796189377009987630308421475882643109989755176153126585890877603840000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60555403216000478789419621311262600896593649590625766313800650835420601500274327370080110587841559585978217951400946437789822593832974829732403085311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogK : Rat) * L2.lo))) = N3.frac (1671706218454) 1099511627776 := root129_rdn_cert (1671706218454 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1671706218455 : Int)-1) * 2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000 < (3811814750297099300015194469354074579637759529925716839472590538569173193875537530651753741905633270143448152252185388284035749955095105377021680437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283340793411634415650482639139575281623497679629099276530142268055230185576324640766809221459970575624486789077554438619167683579358044128765018111 rfl
  have hInt118 : (3811814750297099300015194469354074579637759529925716839472590538569173193875537530651753741905633270143448152252185388284035749955095105377021680437 : Int) * 1099511627776 ≤ (1671706218455 : Int) * 2507099988389959972888228612442586975929727541893106546328023911847575080399505212336859035305724399590207046125063435635104153600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223759194978325557237745973303011694306229862264007269797881643792344894823180571570049813845753823965720257047508997015936470020641955871234981888 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) / q11EdgeS003G013082P00LogDown)) + ((q11EdgeS003G013082P00LogK : Rat) * L2.hi))) = N3.frac (1671706218455) 1099511627776 := root129_rup_cert (1671706218455 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G013082P00LogPositive.lo = N3.frac (835853109227) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G013082P00LogPositive.hi = N3.frac (1671706218455) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1671706218454 : Int) * 549755813888 = (835853109227 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogK : Rat) * L2.lo))) = q11EdgeS003G013082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1671706218455 : Int) * 1099511627776 = (1671706218455 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G013082P00LogY * q11EdgeS003G013082P00LogP6) / ((1 : Rat) - (q11EdgeS003G013082P00LogY ^ 2))))) + ((q11EdgeS003G013082P00LogUp - q11EdgeS003G013082P00LogDown) / q11EdgeS003G013082P00LogDown)) + ((q11EdgeS003G013082P00LogK : Rat) * L2.hi))) = q11EdgeS003G013082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G013082P00LogValue : QI := ⟨((835853109227 : Rat) / 549755813888), ((1671706218455 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P00LogValue_exact : logI q11EdgeS003G013082P00LogArgument = q11EdgeS003G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P00LogArgument q11EdgeS003G013082P00LogK q11EdgeS003G013082P00LogPositive q11EdgeS003G013082P00LogValue q11EdgeS003G013082P00LogK_exact q11EdgeS003G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00LogArgument = N3.frac (7339171773799391777892070669598435645589121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (7339171773799391777892070669598435645589121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7339171773799391777892070669598435645589120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P00LogPositive.lo = N3.frac (835853109227) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G013082P00LogPositive.hi = N3.frac (1671706218455) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P00LogValue.lo = N3.frac (835853109227) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G013082P00LogValue.hi = N3.frac (1671706218455) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (835853109227 : Int) * 549755813888 = (835853109227 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G013082P00LogPositive.lo = q11EdgeS003G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1671706218455 : Int) * 1099511627776 = (1671706218455 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P00LogPositive.hi = q11EdgeS003G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P00AtanMagnitude : Rat := ((2688819736243985794239 : Rat) / 330787242475000000000)
def q11EdgeS003G013082P00AtanReduced : Rat := ((330787242475000000000 : Rat) / 2688819736243985794239)
def q11EdgeS003G013082P00AtanRatio : Rat := ((330787242475000000000 : Rat) / 2688819736243985794239)
def q11EdgeS003G013082P00AtanDown : Rat := ((135265452911 : Rat) / 1099511627776)
def q11EdgeS003G013082P00AtanUp : Rat := ((8454090807 : Rat) / 68719476736)
def q11EdgeS003G013082P00AtanIndex : Nat := 0
theorem q11EdgeS003G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P00AtanArgument = q11EdgeS003G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P00AtanArgument = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (2688819736243985794239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688819736243985794239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P00AtanMagnitude = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2688819736243985794239 : Int) * 330787242475000000000 = (2688819736243985794239 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082P00AtanArgument = q11EdgeS003G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P00AtanMagnitude = q11EdgeS003G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P00AtanMagnitude = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (2688819736243985794239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358032493768985794238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (2688819736243985794239 : Int) = (330787242475000000000 : Int) * 1 * (2688819736243985794239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P00AtanMagnitude) = N3.frac (330787242475000000000) (2688819736243985794239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P00AtanReduced = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hInt14 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 2688819736243985794239 = (330787242475000000000 : Int) * 2688819736243985794239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P00AtanMagnitude) = q11EdgeS003G013082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P00AtanIndex_exact : atIdx q11EdgeS003G013082P00AtanReduced = q11EdgeS003G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P00AtanReduced = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2688819736243985794239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2688819736243985794238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 2688819736243985794239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42521796443985794238 rfl
  have hBridge13 : q11EdgeS003G013082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082P00AtanIndex]
theorem q11EdgeS003G013082P00AtanRatio_exact : (q11EdgeS003G013082P00AtanReduced - (q11EdgeS003G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P00AtanReduced * ((q11EdgeS003G013082P00AtanIndex : Rat) / 4)) = q11EdgeS003G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P00AtanReduced = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 2688819736243985794239) * (2688819736243985794239 : Int) = (330787242475000000000 : Int) * 2688819736243985794239 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082P00AtanReduced - ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (2688819736243985794239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2688819736243985794239 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082P00AtanReduced * ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P00AtanReduced * ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (2688819736243985794239 : Int) = (330787242475000000000 : Int) * 2688819736243985794239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P00AtanReduced - ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P00AtanReduced * ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (2688819736243985794239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P00AtanRatio = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hInt35 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2688819736243985794239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 2688819736243985794239 = (330787242475000000000 : Int) * 2688819736243985794239 := rfl
  have hBridge38 : ((q11EdgeS003G013082P00AtanReduced - ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P00AtanReduced * ((q11EdgeS003G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P00AtanDown_exact : rdn q11EdgeS003G013082P00AtanRatio = q11EdgeS003G013082P00AtanDown := by
  have hBridge1 : q11EdgeS003G013082P00AtanRatio = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hInt2 : 0 < (2688819736243985794239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135265452911 : Int) * 2688819736243985794239 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2143356528011610420271 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((135265452911 : Int)+1) * 2688819736243985794239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545463208232375373967 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P00AtanRatio) = N3.frac (135265452911) 1099511627776 := root129_rdn_cert (135265452911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135265452911 : Int) * 1099511627776 = (135265452911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P00AtanRatio) = q11EdgeS003G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P00AtanUp_exact : rup q11EdgeS003G013082P00AtanRatio = q11EdgeS003G013082P00AtanUp := by
  have hBridge1 : q11EdgeS003G013082P00AtanRatio = N3.frac (330787242475000000000) (2688819736243985794239) := rfl
  have hInt2 : 0 < (2688819736243985794239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135265452912 : Int)-1) * 2688819736243985794239 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143356528011610420270 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (135265452912 : Int) * 2688819736243985794239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545463208232375373968 rfl
  have hBridge5 : (rup q11EdgeS003G013082P00AtanRatio) = N3.frac (135265452912) 1099511627776 := root129_rup_cert (135265452912 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P00AtanUp = N3.frac (8454090807) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135265452912 : Int) * 68719476736 = (8454090807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P00AtanRatio) = q11EdgeS003G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P00AtanH0 : Rat := ((8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G013082P00AtanH1 : Rat := ((2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G013082P00AtanH2 : Rat := ((1211342244829103812025332150518824768465891137929193891174373074299145558693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G013082P00AtanH3 : Rat := ((143006558491900403405834085404206657909502320572415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G013082P00AtanH4 : Rat := ((13133513330999959296402647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P00AtanP1 : Rat := ((18296742751217958373921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G013082P00AtanP2 : Rat := ((334770795304246904597165114246104286452914241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G013082P00AtanP3 : Rat := ((6125215122302450489383122977023991160994815223925682167900023908961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G013082P00AtanP4 : Rat := ((112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G013082P00AtanP5 : Rat := ((2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G013082P00AtanP6 : Rat := ((37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G013082P00AtanH6_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 6 0 = q11EdgeS003G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P00AtanH5_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 5 1 = q11EdgeS003G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18296742751217958373921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH6)) = q11EdgeS003G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 5 0 q11EdgeS003G013082P00AtanH6 q11EdgeS003G013082P00AtanH5 q11EdgeS003G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38f7e15d301a7ab1 : q11EdgeS003G013082P00AtanH4 = N3.frac (13133513330999959296402647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanH4_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 4 2 = q11EdgeS003G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH4 = N3.frac (13133513330999959296402647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38f7e15d301a7ab1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18296742751217958373921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18296742751217958373921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH5) = N3.frac (-18296742751217958373921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18296742751217958373921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13133513330999959296402647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH5)) = N3.frac (13133513330999959296402647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13133513330999959296402647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13133513330999959296402647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH5)) = q11EdgeS003G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 4 1 q11EdgeS003G013082P00AtanH5 q11EdgeS003G013082P00AtanH4 q11EdgeS003G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a1bb6ca583baed0 : q11EdgeS003G013082P00AtanH3 = N3.frac (143006558491900403405834085404206657909502320572415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanH3_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 3 3 = q11EdgeS003G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH3 = N3.frac (143006558491900403405834085404206657909502320572415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a1bb6ca583baed0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH4 = N3.frac (13133513330999959296402647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38f7e15d301a7ab1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18296742751217958373921 : Int) * (13133513330999959296402647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-240300514836997928047244719243623005205000168887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH4) = N3.frac (-240300514836997928047244719243623005205000168887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-240300514836997928047244719243623005205000168887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143006558491900403405834085404206657909502320572415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH4)) = N3.frac (143006558491900403405834085404206657909502320572415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143006558491900403405834085404206657909502320572415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143006558491900403405834085404206657909502320572415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH4)) = q11EdgeS003G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 3 2 q11EdgeS003G013082P00AtanH4 q11EdgeS003G013082P00AtanH3 q11EdgeS003G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6919c2cb82f94918 : q11EdgeS003G013082P00AtanH2 = N3.frac (1211342244829103812025332150518824768465891137929193891174373074299145558693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanH2_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 2 4 = q11EdgeS003G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH2 = N3.frac (1211342244829103812025332150518824768465891137929193891174373074299145558693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6919c2cb82f94918
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH3 = N3.frac (143006558491900403405834085404206657909502320572415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4a1bb6ca583baed0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18296742751217958373921 : Int) * (143006558491900403405834085404206657909502320572415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2616554212463305675178603499203552600511040521122009360780004639327989215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH3) = N3.frac (-2616554212463305675178603499203552600511040521122009360780004639327989215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2616554212463305675178603499203552600511040521122009360780004639327989215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211342244829103812025332150518824768465891137929193891174373074299145558693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH3)) = N3.frac (1211342244829103812025332150518824768465891137929193891174373074299145558693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211342244829103812025332150518824768465891137929193891174373074299145558693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211342244829103812025332150518824768465891137929193891174373074299145558693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH3)) = q11EdgeS003G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 2 3 q11EdgeS003G013082P00AtanH3 q11EdgeS003G013082P00AtanH2 q11EdgeS003G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e7a68b13bc97a55e : q11EdgeS003G013082P00AtanH1 = N3.frac (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanH1_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 1 5 = q11EdgeS003G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH1 = N3.frac (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7a68b13bc97a55e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH2 = N3.frac (1211342244829103812025332150518824768465891137929193891174373074299145558693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6919c2cb82f94918
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18296742751217958373921 : Int) * (1211342244829103812025332150518824768465891137929193891174373074299145558693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22163617437320994592445727990777291812654552131695884429793444851907168894850840267135415346045253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH2) = N3.frac (-22163617437320994592445727990777291812654552131695884429793444851907168894850840267135415346045253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22163617437320994592445727990777291812654552131695884429793444851907168894850840267135415346045253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH2)) = N3.frac (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH2)) = q11EdgeS003G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 1 4 q11EdgeS003G013082P00AtanH2 q11EdgeS003G013082P00AtanH1 q11EdgeS003G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_25faebc9ea092b78 : q11EdgeS003G013082P00AtanH0 = N3.frac (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanH0_exact : hsum (-q11EdgeS003G013082P00AtanDown ^ 2) 0 6 = q11EdgeS003G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge8 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (-18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P00AtanH0 = N3.frac (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25faebc9ea092b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P00AtanH1 = N3.frac (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e7a68b13bc97a55e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18296742751217958373921 : Int) * (2444901409051330150573804342635055400553469171190238064859039612182756614381788995009385795065700027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-44733732133502497454932982687441456618179633453313349819141928729792257377336380233995516694857897049778230000246485795867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH1) = N3.frac (-44733732133502497454932982687441456618179633453313349819141928729792257377336380233995516694857897049778230000246485795867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-44733732133502497454932982687441456618179633453313349819141928729792257377336380233995516694857897049778230000246485795867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH1)) = N3.frac (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P00AtanDown ^ 2)) * q11EdgeS003G013082P00AtanH1)) = q11EdgeS003G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P00AtanDown ^ 2) 0 5 q11EdgeS003G013082P00AtanH1 q11EdgeS003G013082P00AtanH0 q11EdgeS003G013082P00AtanH1_exact hBridge33
theorem q11EdgeS003G013082P00AtanP0_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e322e3ee43678d84 : q11EdgeS003G013082P00AtanP1 = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP1_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP1 = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e322e3ee43678d84
  have hBridge2 : q11EdgeS003G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP0 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18296742751217958373921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18296742751217958373921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP0 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 0 q11EdgeS003G013082P00AtanP0 q11EdgeS003G013082P00AtanP1 q11EdgeS003G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_286295023c29f4d2 : q11EdgeS003G013082P00AtanP2 = N3.frac (334770795304246904597165114246104286452914241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP2_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP2 = N3.frac (334770795304246904597165114246104286452914241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_286295023c29f4d2
  have hBridge2 : q11EdgeS003G013082P00AtanP1 = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e322e3ee43678d84
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18296742751217958373921 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (334770795304246904597165114246104286452914241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP1 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (334770795304246904597165114246104286452914241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334770795304246904597165114246104286452914241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (334770795304246904597165114246104286452914241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP1 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 1 q11EdgeS003G013082P00AtanP1 q11EdgeS003G013082P00AtanP2 q11EdgeS003G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_12729824f49d3eff : q11EdgeS003G013082P00AtanP3 = N3.frac (6125215122302450489383122977023991160994815223925682167900023908961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP3_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP3 = N3.frac (6125215122302450489383122977023991160994815223925682167900023908961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12729824f49d3eff
  have hBridge2 : q11EdgeS003G013082P00AtanP2 = N3.frac (334770795304246904597165114246104286452914241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_286295023c29f4d2
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334770795304246904597165114246104286452914241 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6125215122302450489383122977023991160994815223925682167900023908961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP2 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (6125215122302450489383122977023991160994815223925682167900023908961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6125215122302450489383122977023991160994815223925682167900023908961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6125215122302450489383122977023991160994815223925682167900023908961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP2 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 2 q11EdgeS003G013082P00AtanP2 q11EdgeS003G013082P00AtanP3 q11EdgeS003G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_819507036dd586e4 : q11EdgeS003G013082P00AtanP4 = N3.frac (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP4_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP4 = N3.frac (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_819507036dd586e4
  have hBridge2 : q11EdgeS003G013082P00AtanP3 = N3.frac (6125215122302450489383122977023991160994815223925682167900023908961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12729824f49d3eff
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6125215122302450489383122977023991160994815223925682167900023908961 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP3 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP3 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 3 q11EdgeS003G013082P00AtanP3 q11EdgeS003G013082P00AtanP4 q11EdgeS003G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bc4fd0553c76026 : q11EdgeS003G013082P00AtanP5 = N3.frac (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP5_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP5 = N3.frac (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc4fd0553c76026
  have hBridge2 : q11EdgeS003G013082P00AtanP4 = N3.frac (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_819507036dd586e4
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112071485388637981349130419041824805986472881154202573815173424528475016006205161700606081 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP4 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP4 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 4 q11EdgeS003G013082P00AtanP4 q11EdgeS003G013082P00AtanP5 q11EdgeS003G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_159559a7407a0ad1 : q11EdgeS003G013082P00AtanP6 = N3.frac (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanP6_exact : (q11EdgeS003G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P00AtanP6 = N3.frac (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_159559a7407a0ad1
  have hBridge2 : q11EdgeS003G013082P00AtanP5 = N3.frac (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bc4fd0553c76026
  have hBridge3 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135265452911 : Int) * (135265452911 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18296742751217958373921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P00AtanDown ^ 2) = (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanDown) := pow_two q11EdgeS003G013082P00AtanDown
  have hBridge10 : (q11EdgeS003G013082P00AtanDown ^ 2) = N3.frac (18296742751217958373921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2050543137902791321731193839900896776666692561917613391136850647693409015002982694014934069533449799454924413601 : Int) * (18296742751217958373921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P00AtanP5 * (q11EdgeS003G013082P00AtanDown ^ 2)) = N3.frac (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P00AtanP5 * (q11EdgeS003G013082P00AtanDown ^ 2)) = q11EdgeS003G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P00AtanDown ^ 2) 5 q11EdgeS003G013082P00AtanP5 q11EdgeS003G013082P00AtanP6 q11EdgeS003G013082P00AtanP5_exact hBridge19
def q11EdgeS003G013082P00AtanSeries : QI := ⟨((18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Rat) / (45045 * 2 ^ 520)), ((18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G013082P00AtanShifted : QI := ⟨((18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Rat) / (45045 * 2 ^ 520)), ((18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G013082P00AtanPositive : QI := ⟨((4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G013082P00AtanValue : QI := ⟨((1592519643885 : Rat) / 1099511627776), ((1592519643887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7efc896e0cd7de7a : q11EdgeS003G013082P00AtanSeries.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4f04f1783accc08 : q11EdgeS003G013082P00AtanSeries.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanSeries_exact : atser q11EdgeS003G013082P00AtanRatio = q11EdgeS003G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P00AtanRatio q11EdgeS003G013082P00AtanDown q11EdgeS003G013082P00AtanUp q11EdgeS003G013082P00AtanH0 q11EdgeS003G013082P00AtanP6 q11EdgeS003G013082P00AtanSeries
    q11EdgeS003G013082P00AtanDown_exact q11EdgeS003G013082P00AtanUp_exact q11EdgeS003G013082P00AtanH0_exact q11EdgeS003G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00AtanDown = N3.frac (135265452911) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P00AtanUp = N3.frac (8454090807) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G013082P00AtanH0 = N3.frac (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25faebc9ea092b78
  have hBridge7 : q11EdgeS003G013082P00AtanP6 = N3.frac (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_159559a7407a0ad1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135265452911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135265452911 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (135265452911 : Int) * (8902762095437635765702826948302994687934250938699946122139092741683551752911018359157725632420819688875626260885323578751973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1204236146998255208602845167395260559321053560212775109742442503842458356496616861033705822154076080561627694527418737712673003979843403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) = N3.frac (1204236146998255208602845167395260559321053560212775109742442503842458356496616861033705822154076080561627694527418737712673003979843403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135265452911 : Int) * (37518260294482623506543086919434109016882424544643654078900488361455358786486164928355408423431476498884825881213701433675438416099521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) = N3.frac (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat)) = N3.frac (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1204236146998255208602845167395260559321053560212775109742442503842458356496616861033705822154076080561627694527418737712673003979843403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) - ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat))) = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1204236146998255208602845167395260559321053560212775109742442503842458356496616861033705822154076080561627694527418737712673003979843403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5074924471165980303032045624093294523990350101267006808084487087111343381362054445269438186771843133395108559247746010804838204730190182115155631 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18925818223270158217849802805571858890423044869696165819019193693338477792667299511616130844974426564903305086317511463190701687128975615190964500999246234701479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) + ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat))) = N3.frac (18925818223270158217849802805571858890423044869696165819019193693338477792667299511616130844974426564903305086317511463190701687128975615190964500999246234701479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8454090807 : Int) * 1099511627776 - (135265452911 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G013082P00AtanUp - q11EdgeS003G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18925818223270158217849802805571858890423044869696165819019193693338477792667299511616130844974426564903305086317511463190701687128975615190964500999246234701479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) + ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P00AtanUp - q11EdgeS003G013082P00AtanDown)) = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082P00AtanSeries.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7efc896e0cd7de7a
  have hBridge52 : q11EdgeS003G013082P00AtanSeries.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4f04f1783accc08
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) - ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat))) = q11EdgeS003G013082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanH0) + ((q11EdgeS003G013082P00AtanDown * q11EdgeS003G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P00AtanUp - q11EdgeS003G013082P00AtanDown)) = q11EdgeS003G013082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7f1a9640076c8166 : q11EdgeS003G013082P00AtanShifted.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_360d1840b37d5144 : q11EdgeS003G013082P00AtanShifted.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanShifted_exact : atanS q11EdgeS003G013082P00AtanReduced = q11EdgeS003G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P00AtanReduced q11EdgeS003G013082P00AtanRatio q11EdgeS003G013082P00AtanIndex q11EdgeS003G013082P00AtanSeries q11EdgeS003G013082P00AtanShifted
    q11EdgeS003G013082P00AtanIndex_exact q11EdgeS003G013082P00AtanRatio_exact q11EdgeS003G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00AtanSeries.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7efc896e0cd7de7a
  have hBridge5 : q11EdgeS003G013082P00AtanSeries.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4f04f1783accc08
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082P00AtanSeries.lo) = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082P00AtanSeries.hi) = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082P00AtanShifted.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1a9640076c8166
  have hBridge17 : q11EdgeS003G013082P00AtanShifted.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_360d1840b37d5144
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082P00AtanSeries.lo) = q11EdgeS003G013082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082P00AtanSeries.hi) = q11EdgeS003G013082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_90164cdabe71399b : q11EdgeS003G013082P00AtanPositive.lo = N3.frac (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abce383e8f4b0455 : q11EdgeS003G013082P00AtanPositive.hi = N3.frac (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P00AtanPositive_exact : atanP q11EdgeS003G013082P00AtanMagnitude = q11EdgeS003G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P00AtanMagnitude q11EdgeS003G013082P00AtanReduced q11EdgeS003G013082P00AtanShifted q11EdgeS003G013082P00AtanPositive
    q11EdgeS003G013082P00AtanReduced_exact q11EdgeS003G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00AtanMagnitude = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (2688819736243985794239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358032493768985794238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P00AtanShifted.lo = N3.frac (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f1a9640076c8166
  have hBridge24 : q11EdgeS003G013082P00AtanShifted.hi = N3.frac (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_360d1840b37d5144
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18925818223410777381298786675634442937639078045938611422355537318828928517913624381591267187332745753315800082158405867303065448457301069255438041810868075679399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P00AtanShifted.hi) = N3.frac (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (18925818223234988991264622562071846814248078338644912692817413336158452297153617901983291807668709358268976213403083360875114807274098086432184283037188206178649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P00AtanShifted.lo) = N3.frac (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P00AtanPositive.lo = N3.frac (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90164cdabe71399b
  have hBridge46 : q11EdgeS003G013082P00AtanPositive.hi = N3.frac (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abce383e8f4b0455
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P00AtanShifted.hi) = q11EdgeS003G013082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P00AtanShifted.lo) = q11EdgeS003G013082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P00AtanValue_exact : atanI q11EdgeS003G013082P00AtanArgument = q11EdgeS003G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P00AtanArgument q11EdgeS003G013082P00AtanMagnitude q11EdgeS003G013082P00AtanPositive q11EdgeS003G013082P00AtanValue
    q11EdgeS003G013082P00AtanMagnitude_exact q11EdgeS003G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00AtanArgument = N3.frac (2688819736243985794239) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (2688819736243985794239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688819736243985794239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P00AtanPositive.lo = N3.frac (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90164cdabe71399b
  have hBridge10 : q11EdgeS003G013082P00AtanPositive.hi = N3.frac (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abce383e8f4b0455
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1592519643885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 603178453363260041876117266175135169082733777166430969202688811117494035525847576573657072762591765458331469630993432951606301719817728690326087996841539520112748749737951232 rfl
  have hInt13 : (4271293260559294946806613327859715224954477145711445365930211164300951643614771896729773496910492420986349798446976512831496041294894015264140213131935374470187939299212405557 : Int) * 1099511627776 < ((1592519643885 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2345819145290374168818765331696848907149239042113766099642808382400312901655123729920680953413815289718902344099525435020597524702370421911417582508427298879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P00AtanPositive.lo) = N3.frac (1592519643885) 1099511627776 := root129_rdn_cert (1592519643885 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1592519643887 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1340730608291184972057353007016025840651913964992432300923523869834460967037142009919025275520247426804699798729824989124723391301145552843564532683252426425878453218101428223 rfl
  have hInt17 : (4271293260562647844275318050074682083053830917131547525873179118276779131582748285582951661610130881855499495107768111294560834348516759270277282045343614980214746946172343499 : Int) * 1099511627776 ≤ (1592519643887 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1608266990362449238637529590855958235580058854287764767921973323683345970143829296575312750656159628372534015000693878847480435121042597758179137822016411974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G013082P00AtanPositive.hi) = N3.frac (1592519643887) 1099511627776 := root129_rup_cert (1592519643887 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P00AtanValue.lo = N3.frac (1592519643885) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082P00AtanValue.hi = N3.frac (1592519643887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592519643885 : Int) * 1099511627776 = (1592519643885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P00AtanPositive.lo) = q11EdgeS003G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592519643887 : Int) * 1099511627776 = (1592519643887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P00AtanPositive.hi) = q11EdgeS003G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P00 : EV := ⟨⟨((-8987238101 : Rat) / 68719476736), ((-71897904807 : Rat) / 549755813888)⟩, ⟨((835853109227 : Rat) / 1099511627776), ((1671706218455 : Rat) / 2199023255552)⟩, ⟨((1592519643885 : Rat) / 1099511627776), ((1592519643887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082P00AtU_exact : edge q11EdgeS003G013082P00U q11EdgeS003G013082Y = q11EdgeS003G013082P00 := by
  refine q11Edge082_exact q11EdgeS003G013082P00U q11EdgeS003G013082Y q11EdgeS003G013082P00LogArgument q11EdgeS003G013082P00AtanArgument q11EdgeS003G013082P00LogValue q11EdgeS003G013082P00AtanValue q11EdgeS003G013082P00
    q11EdgeS003G013082P00LogArgument_exact q11EdgeS003G013082P00AtanArgument_exact q11EdgeS003G013082P00LogValue_exact q11EdgeS003G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P00U = N3.frac (2688819736243985794239) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (2688819736243985794239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688819736243985794239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P00LogValue.lo = N3.frac (835853109227) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G013082P00LogValue.hi = N3.frac (1671706218455) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (835853109227 : Int) * (1099511627776 : Int) = (835853109227 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) = N3.frac (835853109227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1671706218455 : Int) * (2199023255552 : Int) = (1671706218455 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) = N3.frac (1671706218455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P00AtanValue.lo = N3.frac (1592519643885) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082P00AtanValue.hi = N3.frac (1592519643887) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((835853109227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-263658518549 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-263658518549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2688819736243985794239 : Int) * (-263658518549 : Int) * (1392742927214623176127078727680000 : Int) = (-708930228303402216120055878839211 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-708930228303402216120055878839211) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1592519643885 : Int) * (4352321647545697425397121024 : Int) = (1646203692462462956298046875 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.lo) = N3.frac (1646203692462462956298046875) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-708930228303402216120055878839211 : Int) * 4352321647545697425397121024 + (1646203692462462956298046875 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (-182145046715414070104680878839211 : Int) * 1392742927214623176127078727680000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.lo)) = N3.frac (-182145046715414070104680878839211) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1671706218455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-527317037097 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-527317037097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2688819736243985794239 : Int) * (-527317037097 : Int) * (2785485854429246352254157455360000 : Int) = (-1417860456604115612503867771884183 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1417860456604115612503867771884183) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1592519643887 : Int) * (4352321647545697425397121024 : Int) = (1646203692464530376563515625 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.hi) = N3.frac (1646203692464530376563515625) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1417860456604115612503867771884183 : Int) * 4352321647545697425397121024 + (1646203692464530376563515625 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (-364290093426816171503217771884183 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.hi)) = N3.frac (-364290093426816171503217771884183) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-143795809616 : Int) * 1392742927214623176127078727680000 ≤ (-182145046715414070104680878839211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384012954899597138193669385355264 rfl
  have hInt80 : (-182145046715414070104680878839211 : Int) * 1099511627776 < ((-143795809616 : Int)+1) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008729972315026037933409342324735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.lo))) = N3.frac (-143795809616) 1099511627776 := root129_rdn_cert (-143795809616 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-143795809614 : Int)-1) * 2785485854429246352254157455360000 < (-364290093426816171503217771884183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2393746298048694356989524408532991 rfl
  have hInt84 : (-364290093426816171503217771884183 : Int) * 1099511627776 ≤ (-143795809614 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391739556380551995264633046827008 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.hi))) = N3.frac (-143795809614) 1099511627776 := root129_rup_cert (-143795809614 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P00.g.lo = N3.frac (-8987238101) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-143795809616 : Int) * 68719476736 = (-8987238101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.lo))) = q11EdgeS003G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P00.g.hi = N3.frac (-71897904807) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-143795809614 : Int) * 549755813888 = (-71897904807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P00AtanValue.hi))) = q11EdgeS003G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P00.l.lo = N3.frac (835853109227) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (835853109227 : Int) * 1099511627776 = (835853109227 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.lo) = q11EdgeS003G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P00.l.hi = N3.frac (1671706218455) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1671706218455 : Int) * 2199023255552 = (1671706218455 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P00LogValue.hi) = q11EdgeS003G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P00.a.lo = N3.frac (1592519643885) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592519643885 : Int) * 1099511627776 = (1592519643885 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082P00AtanValue.lo = q11EdgeS003G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P00.a.hi = N3.frac (1592519643887) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1592519643887 : Int) * 1099511627776 = (1592519643887 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082P00AtanValue.hi = q11EdgeS003G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P00_exact : edge (q11EdgeS003G013082X - pinnedEdge 0) q11EdgeS003G013082Y = q11EdgeS003G013082P00 := by
  rw [q11EdgeS003G013082P00U_exact]
  exact q11EdgeS003G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
