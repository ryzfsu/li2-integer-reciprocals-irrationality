/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082E0U : Rat := ((30076715578353367961 : Rat) / 12521866988326445000)
def q11EdgeS001G014082E0LogArgument : Rat := ((906042228399698047205124461831861297521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082E0AtanArgument : Rat := ((30076715578353367961 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082E0U_exact : q11EdgeS001G014082X = q11EdgeS001G014082E0U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082E0U = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30076715578353367961 : Int) * 12521866988326445000 = (30076715578353367961 : Int) * 12521866988326445000 := rfl
  have hBridge6 : q11EdgeS001G014082X = q11EdgeS001G014082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G014082E0LogArgument_exact : q11EdgeS001G014082E0U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082E0LogArgument := by
  have hBridge1 : q11EdgeS001G014082E0U = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30076715578353367961 : Int) * (30076715578353367961 : Int) * (156797152873339593881901886338025000000 : Int) = (904608819981164169398874461831861297521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082E0U * q11EdgeS001G014082E0U) = N3.frac (904608819981164169398874461831861297521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0U ^ 2) = (q11EdgeS001G014082E0U * q11EdgeS001G014082E0U) := pow_two q11EdgeS001G014082E0U
  have hBridge8 : (q11EdgeS001G014082E0U ^ 2) = N3.frac (904608819981164169398874461831861297521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((904608819981164169398874461831861297521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082E0U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082E0LogArgument = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 = (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082E0U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082E0AtanArgument_exact : q11EdgeS001G014082E0U / q11EdgeS001G014082Y = q11EdgeS001G014082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G014082E0U = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30076715578353367961 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (30076715578353367961 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082E0U / q11EdgeS001G014082Y) = N3.frac (30076715578353367961) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082E0AtanArgument = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30076715578353367961 : Int) * 1197250357500000000 = (30076715578353367961 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082E0U / q11EdgeS001G014082Y) = q11EdgeS001G014082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082E0LogK : Int := 3
def q11EdgeS001G014082E0LogDown : Rat := ((794182122511 : Rat) / 1099511627776)
def q11EdgeS001G014082E0LogUp : Rat := ((49636382657 : Rat) / 68719476736)
def q11EdgeS001G014082E0LogY : Rat := ((-305329505265 : Rat) / 1893693750287)
theorem q11EdgeS001G014082E0LogK_exact : logRed q11EdgeS001G014082E0LogArgument = q11EdgeS001G014082E0LogK := by
  have hBridge1 : q11EdgeS001G014082E0LogArgument = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1253828342077266678991949021509195119 : Int) * 906042228399698047205124461831861297521 + (7245166154286368180025303482623151188 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082E0LogArgument.num = (906042228399698047205124461831861297521 : Int) ∧ q11EdgeS001G014082E0LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (-1253828342077266678991949021509195119) (7245166154286368180025303482623151188) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 906042228399698047205124461831861297521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (906042228399698047205124461831861297521 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 906042228399698047205124461831861297521 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906042228399698047205124461831861297521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082E0LogArgument / pow2z (3 : Int)) = N3.frac (906042228399698047205124461831861297521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (906042228399698047205124461831861297521 : Int) * 3 ≤ (4 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2299382206747772862605486977321216107437 rfl
  have hBridge42 : (q11EdgeS001G014082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1254377222986716751055215090704200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254377222986716751055215090704199999999 rfl
  have hInt45 : (2 : Int) * 1254377222986716751055215090704200000000 ≤ (906042228399698047205124461831861297521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209372239225660639504943204087183892563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G014082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 906042228399698047205124461831861297521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G014082E0LogDown_exact : rdn (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK) = q11EdgeS001G014082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogArgument = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906042228399698047205124461831861297521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK) = N3.frac (906042228399698047205124461831861297521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1254377222986716751055215090704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794182122511 : Int) * 1254377222986716751055215090704200000000 ≤ (906042228399698047205124461831861297521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501727317206164706326856394923943543296 rfl
  have hInt18 : (906042228399698047205124461831861297521 : Int) * 1099511627776 < ((794182122511 : Int)+1) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752649905780552044728358695780256456703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK)) = N3.frac (794182122511) 1099511627776 := root129_rdn_cert (794182122511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082E0LogDown = N3.frac (794182122511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794182122511 : Int) * 1099511627776 = (794182122511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK)) = q11EdgeS001G014082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082E0LogUp_exact : rup (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK) = q11EdgeS001G014082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G014082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G014082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogArgument = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1254377222986716751055215090704200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906042228399698047205124461831861297521 : Int) * 1 * (1254377222986716751055215090704200000000 : Int) = (906042228399698047205124461831861297521 : Int) * 156797152873339593881901886338025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK) = N3.frac (906042228399698047205124461831861297521) (1254377222986716751055215090704200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1254377222986716751055215090704200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794182122512 : Int)-1) * 1254377222986716751055215090704200000000 < (906042228399698047205124461831861297521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501727317206164706326856394923943543295 rfl
  have hInt18 : (906042228399698047205124461831861297521 : Int) * 1099511627776 ≤ (794182122512 : Int) * 1254377222986716751055215090704200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 752649905780552044728358695780256456704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK)) = N3.frac (794182122512) 1099511627776 := root129_rup_cert (794182122512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082E0LogUp = N3.frac (49636382657) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794182122512 : Int) * 68719476736 = (49636382657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082E0LogArgument / pow2z q11EdgeS001G014082E0LogK)) = q11EdgeS001G014082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082E0LogY_exact : logCoordinate q11EdgeS001G014082E0LogDown = q11EdgeS001G014082E0LogY := by
  have hBridge1 : q11EdgeS001G014082E0LogDown = N3.frac (794182122511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794182122511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305329505265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082E0LogDown - (1 : Rat)) = N3.frac (-305329505265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794182122511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893693750287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082E0LogDown + (1 : Rat)) = N3.frac (1893693750287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305329505265 : Int) * 1099511627776 * (1893693750287 : Int) = (-305329505265 : Int) * 1099511627776 * (1893693750287 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082E0LogDown - (1 : Rat)) / (q11EdgeS001G014082E0LogDown + (1 : Rat))) = N3.frac (-305329505265) (1893693750287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082E0LogDown = ((q11EdgeS001G014082E0LogDown - (1 : Rat)) / (q11EdgeS001G014082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082E0LogDown = N3.frac (-305329505265) (1893693750287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt23 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305329505265 : Int) * 1893693750287 = (-305329505265 : Int) * 1893693750287 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082E0LogDown = q11EdgeS001G014082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082E0LogH0 : Rat := ((46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148 : Rat) / 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373)
def q11EdgeS001G014082E0LogH1 : Rat := ((12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597 : Rat) / 38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751)
def q11EdgeS001G014082E0LogH2 : Rat := ((3618288101701866664170615755441610283767071860918786682298766203346116534368 : Rat) / 17754939828487733277413332323735074875000391070823168736136505721933269522465)
def q11EdgeS001G014082E0LogH3 : Rat := ((144380449479161736378285712910098869545345122628471 : Rat) / 990215473965409991390640541337475682908402943216397)
def q11EdgeS001G014082E0LogH4 : Rat := ((40285871179704796802888084 : Rat) / 355021525967728228545654531)
def q11EdgeS001G014082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082E0LogP1 : Rat := ((93226106785369662720225 : Rat) / 3586076019876042712582369)
def q11EdgeS001G014082E0LogP2 : Rat := ((8691106986357147468685395508979974146624050625 : Rat) / 12859941220329999888190136900486697180628609652161)
def q11EdgeS001G014082E0LogP3 : Rat := ((810238067993203746314000410386772212528292526473587210179445611390625 : Rat) / 46116726827240865655619044996714480194806210573566672041913001875151349409)
def q11EdgeS001G014082E0LogP4 : Rat := ((75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625 : Rat) / 165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921)
def q11EdgeS001G014082E0LogP5 : Rat := ((7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625 : Rat) / 593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849)
def q11EdgeS001G014082E0LogP6 : Rat := ((656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625 : Rat) / 2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281)
theorem q11EdgeS001G014082E0LogH6_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 6 0 = q11EdgeS001G014082E0LogH6 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082E0LogH5_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 5 1 = q11EdgeS001G014082E0LogH5 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3586076019876042712582369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH6)) = q11EdgeS001G014082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 5 0 q11EdgeS001G014082E0LogH6 q11EdgeS001G014082E0LogH5 q11EdgeS001G014082E0LogH6_exact hBridge32
theorem q11EdgeS001G014082E0LogH4_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 4 2 = q11EdgeS001G014082E0LogH4 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH4 = N3.frac (40285871179704796802888084) (355021525967728228545654531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39446836218636469838406059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (1 : Int) * (39446836218636469838406059 : Int) = (93226106785369662720225 : Int) * 3586076019876042712582369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH5) = N3.frac (93226106785369662720225) (39446836218636469838406059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39446836218636469838406059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355021525967728228545654531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39446836218636469838406059 + (93226106785369662720225 : Int) * 9) * (355021525967728228545654531 : Int) = (40285871179704796802888084 : Int) * 9 * 39446836218636469838406059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH5)) = N3.frac (40285871179704796802888084) (355021525967728228545654531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355021525967728228545654531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355021525967728228545654531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40285871179704796802888084 : Int) * 355021525967728228545654531 = (40285871179704796802888084 : Int) * 355021525967728228545654531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH5)) = q11EdgeS001G014082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 4 1 q11EdgeS001G014082E0LogH5 q11EdgeS001G014082E0LogH4 q11EdgeS001G014082E0LogH5_exact hBridge32
theorem q11EdgeS001G014082E0LogH3_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 3 3 = q11EdgeS001G014082E0LogH3 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH3 = N3.frac (144380449479161736378285712910098869545345122628471) (990215473965409991390640541337475682908402943216397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH4 = N3.frac (40285871179704796802888084) (355021525967728228545654531) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355021525967728228545654531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141459353423629998770091505905353668986914706173771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (40285871179704796802888084 : Int) * (141459353423629998770091505905353668986914706173771 : Int) = (417299436504533944027743857820742936918630922100 : Int) * 3586076019876042712582369 * 355021525967728228545654531 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH4) = N3.frac (417299436504533944027743857820742936918630922100) (141459353423629998770091505905353668986914706173771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141459353423629998770091505905353668986914706173771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990215473965409991390640541337475682908402943216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141459353423629998770091505905353668986914706173771 + (417299436504533944027743857820742936918630922100 : Int) * 7) * (990215473965409991390640541337475682908402943216397 : Int) = (144380449479161736378285712910098869545345122628471 : Int) * 7 * 141459353423629998770091505905353668986914706173771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH4)) = N3.frac (144380449479161736378285712910098869545345122628471) (990215473965409991390640541337475682908402943216397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990215473965409991390640541337475682908402943216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990215473965409991390640541337475682908402943216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144380449479161736378285712910098869545345122628471 : Int) * 990215473965409991390640541337475682908402943216397 = (144380449479161736378285712910098869545345122628471 : Int) * 990215473965409991390640541337475682908402943216397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH4)) = q11EdgeS001G014082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 3 2 q11EdgeS001G014082E0LogH4 q11EdgeS001G014082E0LogH3 q11EdgeS001G014082E0LogH4_exact hBridge32
theorem q11EdgeS001G014082E0LogH2_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 2 4 = q11EdgeS001G014082E0LogH2 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH2 = N3.frac (3618288101701866664170615755441610283767071860918786682298766203346116534368) (17754939828487733277413332323735074875000391070823168736136505721933269522465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH3 = N3.frac (144380449479161736378285712910098869545345122628471) (990215473965409991390640541337475682908402943216397) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (990215473965409991390640541337475682908402943216397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3550987965697546655482666464747014975000078214164633747227301144386653904493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (144380449479161736378285712910098869545345122628471 : Int) * (3550987965697546655482666464747014975000078214164633747227301144386653904493 : Int) = (13460027200864001737589858138919061753398729350830587014293011791892525975 : Int) * 3586076019876042712582369 * 990215473965409991390640541337475682908402943216397 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH3) = N3.frac (13460027200864001737589858138919061753398729350830587014293011791892525975) (3550987965697546655482666464747014975000078214164633747227301144386653904493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3550987965697546655482666464747014975000078214164633747227301144386653904493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17754939828487733277413332323735074875000391070823168736136505721933269522465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3550987965697546655482666464747014975000078214164633747227301144386653904493 + (13460027200864001737589858138919061753398729350830587014293011791892525975 : Int) * 5) * (17754939828487733277413332323735074875000391070823168736136505721933269522465 : Int) = (3618288101701866664170615755441610283767071860918786682298766203346116534368 : Int) * 5 * 3550987965697546655482666464747014975000078214164633747227301144386653904493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH3)) = N3.frac (3618288101701866664170615755441610283767071860918786682298766203346116534368) (17754939828487733277413332323735074875000391070823168736136505721933269522465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17754939828487733277413332323735074875000391070823168736136505721933269522465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17754939828487733277413332323735074875000391070823168736136505721933269522465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3618288101701866664170615755441610283767071860918786682298766203346116534368 : Int) * 17754939828487733277413332323735074875000391070823168736136505721933269522465 = (3618288101701866664170615755441610283767071860918786682298766203346116534368 : Int) * 17754939828487733277413332323735074875000391070823168736136505721933269522465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH3)) = q11EdgeS001G014082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 2 3 q11EdgeS001G014082E0LogH3 q11EdgeS001G014082E0LogH2 q11EdgeS001G014082E0LogH3_exact hBridge32
theorem q11EdgeS001G014082E0LogH1_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 1 5 = q11EdgeS001G014082E0LogH1 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH1 = N3.frac (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597) (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH2 = N3.frac (3618288101701866664170615755441610283767071860918786682298766203346116534368) (17754939828487733277413332323735074875000391070823168736136505721933269522465) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17754939828487733277413332323735074875000391070823168736136505721933269522465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (3618288101701866664170615755441610283767071860918786682298766203346116534368 : Int) * (12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917 : Int) = (67463782589898141618006884271808112302098596475287029080202187779935829823787102284432864916238560 : Int) * 3586076019876042712582369 * 17754939828487733277413332323735074875000391070823168736136505721933269522465 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH2) = N3.frac (67463782589898141618006884271808112302098596475287029080202187779935829823787102284432864916238560) (12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917 + (67463782589898141618006884271808112302098596475287029080202187779935829823787102284432864916238560 : Int) * 3) * (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 : Int) = (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597 : Int) * 3 * 12734112790656383798177072133815658650656877385952074281774655487888806996263267656619747952721683917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH2)) = N3.frac (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597) (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597 : Int) * 38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 = (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597 : Int) * 38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH2)) = q11EdgeS001G014082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 1 4 q11EdgeS001G014082E0LogH2 q11EdgeS001G014082E0LogH1 q11EdgeS001G014082E0LogH2_exact hBridge32
theorem q11EdgeS001G014082E0LogH0_exact : hsum (q11EdgeS001G014082E0LogY ^ 2) 0 6 = q11EdgeS001G014082E0LogH0 := by
  have hBridge1 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt2 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge6 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge8 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082E0LogH0 = N3.frac (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148) (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082E0LogH1 = N3.frac (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597) (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751) := rfl
  have hInt19 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93226106785369662720225 : Int) * (12936504138426078223031092786631082987563173175377935369015262051228614485734628963473046547470399597 : Int) * (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) = (402006638746095377853024085509238957001007210343983752628229386287850458481364253951748868101289854335582972717564921249775 : Int) * 3586076019876042712582369 * 38202338371969151394531216401446975951970632157856222845323966463666420988789802969859243858165051751 := rfl
  have hBridge23 : ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH1) = N3.frac (402006638746095377853024085509238957001007210343983752628229386287850458481364253951748868101289854335582972717564921249775) (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 + (402006638746095377853024085509238957001007210343983752628229386287850458481364253951748868101289854335582972717564921249775 : Int) * 1) * (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) = (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148 : Int) * 1 * 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH1)) = N3.frac (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148) (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148 : Int) * 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 = (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148 : Int) * 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082E0LogY ^ 2) * q11EdgeS001G014082E0LogH1)) = q11EdgeS001G014082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 0 5 q11EdgeS001G014082E0LogH1 q11EdgeS001G014082E0LogH0 q11EdgeS001G014082E0LogH1_exact hBridge32
theorem q11EdgeS001G014082E0LogP0_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082E0LogP0 := by
  have hBridge1 : q11EdgeS001G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082E0LogP1_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082E0LogP1 := by
  have hBridge1 : q11EdgeS001G014082E0LogP1 = N3.frac (93226106785369662720225) (3586076019876042712582369) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93226106785369662720225 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP0 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93226106785369662720225 : Int) * 3586076019876042712582369 = (93226106785369662720225 : Int) * 3586076019876042712582369 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP0 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 0 q11EdgeS001G014082E0LogP0 q11EdgeS001G014082E0LogP1 q11EdgeS001G014082E0LogP0_exact hBridge19
theorem q11EdgeS001G014082E0LogP2_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082E0LogP2 := by
  have hBridge1 : q11EdgeS001G014082E0LogP2 = N3.frac (8691106986357147468685395508979974146624050625) (12859941220329999888190136900486697180628609652161) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP1 = N3.frac (93226106785369662720225) (3586076019876042712582369) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12859941220329999888190136900486697180628609652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93226106785369662720225 : Int) * (93226106785369662720225 : Int) * (12859941220329999888190136900486697180628609652161 : Int) = (8691106986357147468685395508979974146624050625 : Int) * 3586076019876042712582369 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP1 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (8691106986357147468685395508979974146624050625) (12859941220329999888190136900486697180628609652161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12859941220329999888190136900486697180628609652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12859941220329999888190136900486697180628609652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8691106986357147468685395508979974146624050625 : Int) * 12859941220329999888190136900486697180628609652161 = (8691106986357147468685395508979974146624050625 : Int) * 12859941220329999888190136900486697180628609652161 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP1 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 1 q11EdgeS001G014082E0LogP1 q11EdgeS001G014082E0LogP2 q11EdgeS001G014082E0LogP1_exact hBridge19
theorem q11EdgeS001G014082E0LogP3_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082E0LogP3 := by
  have hBridge1 : q11EdgeS001G014082E0LogP3 = N3.frac (810238067993203746314000410386772212528292526473587210179445611390625) (46116726827240865655619044996714480194806210573566672041913001875151349409) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP2 = N3.frac (8691106986357147468685395508979974146624050625) (12859941220329999888190136900486697180628609652161) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (12859941220329999888190136900486697180628609652161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46116726827240865655619044996714480194806210573566672041913001875151349409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8691106986357147468685395508979974146624050625 : Int) * (93226106785369662720225 : Int) * (46116726827240865655619044996714480194806210573566672041913001875151349409 : Int) = (810238067993203746314000410386772212528292526473587210179445611390625 : Int) * 12859941220329999888190136900486697180628609652161 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP2 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (810238067993203746314000410386772212528292526473587210179445611390625) (46116726827240865655619044996714480194806210573566672041913001875151349409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46116726827240865655619044996714480194806210573566672041913001875151349409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46116726827240865655619044996714480194806210573566672041913001875151349409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (810238067993203746314000410386772212528292526473587210179445611390625 : Int) * 46116726827240865655619044996714480194806210573566672041913001875151349409 = (810238067993203746314000410386772212528292526473587210179445611390625 : Int) * 46116726827240865655619044996714480194806210573566672041913001875151349409 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP2 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 2 q11EdgeS001G014082E0LogP2 q11EdgeS001G014082E0LogP3 q11EdgeS001G014082E0LogP2_exact hBridge19
theorem q11EdgeS001G014082E0LogP4_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082E0LogP4 := by
  have hBridge1 : q11EdgeS001G014082E0LogP4 = N3.frac (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625) (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP3 = N3.frac (810238067993203746314000410386772212528292526473587210179445611390625) (46116726827240865655619044996714480194806210573566672041913001875151349409) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (46116726827240865655619044996714480194806210573566672041913001875151349409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (810238067993203746314000410386772212528292526473587210179445611390625 : Int) * (93226106785369662720225 : Int) * (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 : Int) = (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625 : Int) * 46116726827240865655619044996714480194806210573566672041913001875151349409 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP3 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625) (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625 : Int) * 165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 = (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625 : Int) * 165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP3 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 3 q11EdgeS001G014082E0LogP3 q11EdgeS001G014082E0LogP4 q11EdgeS001G014082E0LogP3_exact hBridge19
theorem q11EdgeS001G014082E0LogP5_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082E0LogP5 := by
  have hBridge1 : q11EdgeS001G014082E0LogP5 = N3.frac (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625) (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP4 = N3.frac (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625) (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75535340648306017916375268602926143645338654467184731178309999654330721272979721682562890625 : Int) * (93226106785369662720225 : Int) * (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 : Int) = (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625 : Int) * 165378088190342646729572365374229333125413992025351614049021499842711779172250229306749973411969921 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP4 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625) (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625 : Int) * 593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 = (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625 : Int) * 593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP4 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 4 q11EdgeS001G014082E0LogP4 q11EdgeS001G014082E0LogP5 q11EdgeS001G014082E0LogP4_exact hBridge19
theorem q11EdgeS001G014082E0LogP6_exact : (q11EdgeS001G014082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082E0LogP6 := by
  have hBridge1 : q11EdgeS001G014082E0LogP6 = N3.frac (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625) (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281) := rfl
  have hBridge2 : q11EdgeS001G014082E0LogP5 = N3.frac (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625) (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849) := rfl
  have hBridge3 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hInt4 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge8 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge10 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge9.trans hBridge8
  have hInt11 : (593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7041865733348250555127298808530655299312263282500686011802327759332908353091417372845743872592965002723076650390625 : Int) * (93226106785369662720225 : Int) * (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 : Int) = (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625 : Int) * 593058396272333141809862253885183934523358525000934335383689112848255073009061619886490496630824261652317197121221262922849 * 3586076019876042712582369 := rfl
  have hBridge15 : (q11EdgeS001G014082E0LogP5 * (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625) (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625 : Int) * 2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 = (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625 : Int) * 2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 := rfl
  have hBridge19 : (q11EdgeS001G014082E0LogP5 * (q11EdgeS001G014082E0LogY ^ 2)) = q11EdgeS001G014082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0LogY ^ 2) 5 q11EdgeS001G014082E0LogP5 q11EdgeS001G014082E0LogP6 q11EdgeS001G014082E0LogP5_exact hBridge19
def q11EdgeS001G014082E0LogPositive : QI := ⟨((1928689591153 : Rat) / 1099511627776), ((482172397845 : Rat) / 274877906944)⟩
theorem q11EdgeS001G014082E0LogPositive_exact : logPos q11EdgeS001G014082E0LogArgument q11EdgeS001G014082E0LogK = q11EdgeS001G014082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082E0LogArgument q11EdgeS001G014082E0LogK q11EdgeS001G014082E0LogDown q11EdgeS001G014082E0LogUp q11EdgeS001G014082E0LogY q11EdgeS001G014082E0LogH0 q11EdgeS001G014082E0LogP6 q11EdgeS001G014082E0LogPositive
    q11EdgeS001G014082E0LogDown_exact q11EdgeS001G014082E0LogUp_exact q11EdgeS001G014082E0LogY_exact q11EdgeS001G014082E0LogH0_exact q11EdgeS001G014082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0LogDown = N3.frac (794182122511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082E0LogUp = N3.frac (49636382657) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G014082E0LogY = N3.frac (-305329505265) (1893693750287) := rfl
  have hBridge7 : q11EdgeS001G014082E0LogH0 = N3.frac (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148) (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373) := rfl
  have hBridge8 : q11EdgeS001G014082E0LogP6 = N3.frac (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625) (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794182122511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794182122510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893693750287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893693750286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305329505265 : Int) * 1 < (0 : Int) * 1893693750287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305329505264 rfl
  have hBridge16 : q11EdgeS001G014082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082E0LogY) = N3.frac (305329505265) (1893693750287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305329505265) (1893693750287))
  have hInt18 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305329505265 : Int) * (46067503151715747297212417634668401915299613635415927577172291075603491080179108985211517108674758001564007151051602166309148 : Int) * (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) = (-14065767946107197358167628390007864669126609465547193249639085741780588642817927794043148720171747100411138399661507813924774409883664220 : Int) * 1893693750287 * 45665496512969651919359393549159162958298606425071943824544061689315640621697744731259768240573468147228424178334037245059373 := rfl
  have hBridge22 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0) = N3.frac (-14065767946107197358167628390007864669126609465547193249639085741780588642817927794043148720171747100411138399661507813924774409883664220) (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14065767946107197358167628390007864669126609465547193249639085741780588642817927794043148720171747100411138399661507813924774409883664220 : Int) * (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) = (-28131535892214394716335256780015729338253218931094386499278171483561177285635855588086297440343494200822276799323015627849548819767328440 : Int) * 1 * 86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) = N3.frac (-28131535892214394716335256780015729338253218931094386499278171483561177285635855588086297440343494200822276799323015627849548819767328440) (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4027417904890646431974140124217223244809659124238914130538288222554545832265377038359013573486377231787478681343201213547452356604460110455585897957336228093647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305329505265 : Int) * (656485726825359457087681816790135363478429037307689158788750169234690949424420992901085875733258170912885700860161355259855204746337890625 : Int) * (4027417904890646431974140124217223244809659124238914130538288222554545832265377038359013573486377231787478681343201213547452356604460110455585897957336228093647 : Int) = (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 1893693750287 * 2126752493258357359213437527648262383700958943396596685067722789886226002260413108355178872712887654257125749383397459845034227751417190393604649281 := rfl
  have hBridge32 : ((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) = N3.frac (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625) (4027417904890646431974140124217223244809659124238914130538288222554545832265377038359013573486377231787478681343201213547452356604460110455585897957336228093647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893693750287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305329505265 : Int) * (-305329505265 : Int) * (3586076019876042712582369 : Int) = (93226106785369662720225 : Int) * 1893693750287 * 1893693750287 := rfl
  have hBridge37 : (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) = N3.frac (93226106785369662720225) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082E0LogY ^ 2) = (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogY) := pow_two q11EdgeS001G014082E0LogY
  have hBridge39 : (q11EdgeS001G014082E0LogY ^ 2) = N3.frac (93226106785369662720225) (3586076019876042712582369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3586076019876042712582369 - (93226106785369662720225 : Int) * 1) * (3586076019876042712582369 : Int) = (3492849913090673049862144 : Int) * 1 * 3586076019876042712582369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2)) = N3.frac (3492849913090673049862144) (3586076019876042712582369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4027417904890646431974140124217223244809659124238914130538288222554545832265377038359013573486377231787478681343201213547452356604460110455585897957336228093647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3586076019876042712582369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3922718369914356823193717947614166852507381835372648531653020031423720795493891835597705342199624055451686107477176256130674323719693497824383167075699468009472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3492849913090673049862144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 3586076019876042712582369 * (3922718369914356823193717947614166852507381835372648531653020031423720795493891835597705342199624055451686107477176256130674323719693497824383167075699468009472 : Int) = (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 4027417904890646431974140124217223244809659124238914130538288222554545832265377038359013573486377231787478681343201213547452356604460110455585897957336228093647 * (3492849913090673049862144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))) = N3.frac (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625) (3922718369914356823193717947614166852507381835372648531653020031423720795493891835597705342199624055451686107477176256130674323719693497824383167075699468009472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3922718369914356823193717947614166852507381835372648531653020031423720795493891835597705342199624055451686107477176256130674323719693497824383167075699468009472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * (1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 : Int) = (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 1 * 3922718369914356823193717947614166852507381835372648531653020031423720795493891835597705342199624055451686107477176256130674323719693497824383167075699468009472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2)))) = N3.frac (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625) (1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G014082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G014082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49636382657 : Int) * 1099511627776 - (794182122511 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794182122511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794182122511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794182122511 : Int) = (1 : Int) * 1099511627776 * (794182122511 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) / q11EdgeS001G014082E0LogDown) = N3.frac (1) (794182122511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28131535892214394716335256780015729338253218931094386499278171483561177285635855588086297440343494200822276799323015627849548819767328440 : Int) * 1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 - (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051) * (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) = (-49129616363548322647730667907698305944418364558395742698432639770349312855100617036530384272230088395771457502157560344909809041286826984974467492263578321615805 : Int) * 86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 * 1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) = N3.frac (-49129616363548322647730667907698305944418364558395742698432639770349312855100617036530384272230088395771457502157560344909809041286826984974467492263578321615805) (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49129616363548322647730667907698305944418364558395742698432639770349312855100617036530384272230088395771457502157560344909809041286826984974467492263578321615805 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) * (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Int) = (126322426663783462395255605494541660878894242095715545840295413865743996595177956261423378888838002292763961715661973705795892515168858531482641269953241897797107720796400852511 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogK : Rat) * L2.lo)) = N3.frac (126322426663783462395255605494541660878894242095715545840295413865743996595177956261423378888838002292763961715661973705795892515168858531482641269953241897797107720796400852511) (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28131535892214394716335256780015729338253218931094386499278171483561177285635855588086297440343494200822276799323015627849548819767328440 : Int) * 1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 + (200444462185120942088370886846268400863249687460566958433373115820113211262931598271568627518914986431350204457125851549563495180734627965054931640625 : Int) * 86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051) * (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) = (-49129616332679875471222042826089189370093030825455290829505328171609853018803182502038918138408519757858549591729628858512427902654048727141334785645118848959555 : Int) * 86476465350363421278588677668689170597970261389900283364885834098315616127388722445109305481494026531275132047114609482418021718350790051 * 1961359184957178411596858973807083426253690917686324265826510015711860397746945917798852671099812027725843053738588128065337161859846748912191583537849734004736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) = N3.frac (-49129616332679875471222042826089189370093030825455290829505328171609853018803182502038918138408519757858549591729628858512427902654048727141334785645118848959555) (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794182122511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49129616332679875471222042826089189370093030825455290829505328171609853018803182502038918138408519757858549591729628858512427902654048727141334785645118848959555 : Int) * 794182122511 + (1 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) * (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) = (-49129616332489711712858656931122810425774103203870575546740429242072154462783497525422867075224665359298144918617983155692363247861960719317291590086817576846403 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 * 794182122511 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) / q11EdgeS001G014082E0LogDown)) = N3.frac (-49129616332489711712858656931122810425774103203870575546740429242072154462783497525422867075224665359298144918617983155692363247861960719317291590086817576846403) (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49129616332489711712858656931122810425774103203870575546740429242072154462783497525422867075224665359298144918617983155692363247861960719317291590086817576846403 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672) * (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Int) = (126322426678593362171392521153635805572136856735700918108570108847444273588797418906351813713249855865363776870006357788409892615704480233314587064328845260723647263851574387169 : Int) * 151024657241702737692958140983145423821534200661846968468641271209813250626514835670511655674685526134889915137871285861030961463208199666238751932414429518364672 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) / q11EdgeS001G014082E0LogDown)) + ((q11EdgeS001G014082E0LogK : Rat) * L2.hi)) = N3.frac (126322426678593362171392521153635805572136856735700918108570108847444273588797418906351813713249855865363776870006357788409892615704480233314587064328845260723647263851574387169) (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928689591153 : Int) * 72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 ≤ (126322426663783462395255605494541660878894242095715545840295413865743996595177956261423378888838002292763961715661973705795892515168858531482641269953241897797107720796400852511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34816251438310942273498464026880939917379660752397510748118847285512017422146995182830299042409444334394409560010125531972508558129588262859279329045538869668028426563706945536 rfl
  have hInt115 : (126322426663783462395255605494541660878894242095715545840295413865743996595177956261423378888838002292763961715661973705795892515168858531482641269953241897797107720796400852511 : Int) * 1099511627776 < ((1928689591153 : Int)+1) * 72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37197916939423593751052041126367572265587620904748451236821334069875312931835375036644329250954854550421719713343110600187182996516045275500721249078712266331971573436293054463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogK : Rat) * L2.lo))) = N3.frac (1928689591153) 1099511627776 := root129_rdn_cert (1928689591153 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928689591380 : Int)-1) * 72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 < (126322426678593362171392521153635805572136856735700918108570108847444273588797418906351813713249855865363776870006357788409892615704480233314587064328845260723647263851574387169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43271208130023938099711228690376597067378885757449344590807950372594296061821010398566168180661648955855614541242471290431284061610450164816187786463966229093117696536838406143 rfl
  have hInt119 : (126322426678593362171392521153635805572136856735700918108570108847444273588797418906351813713249855865363776870006357788409892615704480233314587064328845260723647263851574387169 : Int) * 1099511627776 ≤ (1928689591380 : Int) * 72014168377734536024550505153248512182967281657145961984940181355387330353982370219474628293364298884816129273353236132159691554645633538360000578124251136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28742960247710597924839276462871915115588395899696617394132230982793034292161359820908460112702649928960514732110764841728407493035183373543812791660284906906882303463161593856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) / q11EdgeS001G014082E0LogDown)) + ((q11EdgeS001G014082E0LogK : Rat) * L2.hi))) = N3.frac (1928689591380) 1099511627776 := root129_rup_cert (1928689591380 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082E0LogPositive.lo = N3.frac (1928689591153) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G014082E0LogPositive.hi = N3.frac (482172397845) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928689591153 : Int) * 1099511627776 = (1928689591153 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogK : Rat) * L2.lo))) = q11EdgeS001G014082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928689591380 : Int) * 274877906944 = (482172397845 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082E0LogY * q11EdgeS001G014082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082E0LogY) * q11EdgeS001G014082E0LogP6) / ((1 : Rat) - (q11EdgeS001G014082E0LogY ^ 2))))) + ((q11EdgeS001G014082E0LogUp - q11EdgeS001G014082E0LogDown) / q11EdgeS001G014082E0LogDown)) + ((q11EdgeS001G014082E0LogK : Rat) * L2.hi))) = q11EdgeS001G014082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082E0LogValue : QI := ⟨((1928689591153 : Rat) / 1099511627776), ((482172397845 : Rat) / 274877906944)⟩
theorem q11EdgeS001G014082E0LogValue_exact : logI q11EdgeS001G014082E0LogArgument = q11EdgeS001G014082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082E0LogArgument q11EdgeS001G014082E0LogK q11EdgeS001G014082E0LogPositive q11EdgeS001G014082E0LogValue q11EdgeS001G014082E0LogK_exact q11EdgeS001G014082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0LogArgument = N3.frac (906042228399698047205124461831861297521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (906042228399698047205124461831861297521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 906042228399698047205124461831861297520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082E0LogPositive.lo = N3.frac (1928689591153) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082E0LogPositive.hi = N3.frac (482172397845) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G014082E0LogValue.lo = N3.frac (1928689591153) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082E0LogValue.hi = N3.frac (482172397845) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928689591153 : Int) * 1099511627776 = (1928689591153 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082E0LogPositive.lo = q11EdgeS001G014082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482172397845 : Int) * 274877906944 = (482172397845 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G014082E0LogPositive.hi = q11EdgeS001G014082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082E0AtanMagnitude : Rat := ((30076715578353367961 : Rat) / 1197250357500000000)
def q11EdgeS001G014082E0AtanReduced : Rat := ((1197250357500000000 : Rat) / 30076715578353367961)
def q11EdgeS001G014082E0AtanRatio : Rat := ((1197250357500000000 : Rat) / 30076715578353367961)
def q11EdgeS001G014082E0AtanDown : Rat := ((1367742729 : Rat) / 34359738368)
def q11EdgeS001G014082E0AtanUp : Rat := ((43767767329 : Rat) / 1099511627776)
def q11EdgeS001G014082E0AtanIndex : Nat := 0
theorem q11EdgeS001G014082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082E0AtanArgument = q11EdgeS001G014082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082E0AtanArgument = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (30076715578353367961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30076715578353367961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082E0AtanMagnitude = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30076715578353367961 : Int) * 1197250357500000000 = (30076715578353367961 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082E0AtanArgument = q11EdgeS001G014082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082E0AtanMagnitude = q11EdgeS001G014082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G014082E0AtanMagnitude = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (30076715578353367961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28879465220853367960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (30076715578353367961 : Int) = (1197250357500000000 : Int) * 1 * (30076715578353367961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082E0AtanMagnitude) = N3.frac (1197250357500000000) (30076715578353367961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082E0AtanReduced = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hInt14 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 30076715578353367961 = (1197250357500000000 : Int) * 30076715578353367961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082E0AtanMagnitude) = q11EdgeS001G014082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082E0AtanIndex_exact : atIdx q11EdgeS001G014082E0AtanReduced = q11EdgeS001G014082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G014082E0AtanReduced = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30076715578353367961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30076715578353367960 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 30076715578353367961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20498712718353367960 rfl
  have hBridge13 : q11EdgeS001G014082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082E0AtanIndex]
theorem q11EdgeS001G014082E0AtanRatio_exact : (q11EdgeS001G014082E0AtanReduced - (q11EdgeS001G014082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082E0AtanReduced * ((q11EdgeS001G014082E0AtanIndex : Rat) / 4)) = q11EdgeS001G014082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G014082E0AtanReduced = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 30076715578353367961) * (30076715578353367961 : Int) = (1197250357500000000 : Int) * 30076715578353367961 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082E0AtanReduced - ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (30076715578353367961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30076715578353367961 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082E0AtanReduced * ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082E0AtanReduced * ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (30076715578353367961 : Int) = (1197250357500000000 : Int) * 30076715578353367961 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082E0AtanReduced - ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082E0AtanReduced * ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (30076715578353367961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082E0AtanRatio = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hInt35 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30076715578353367961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 30076715578353367961 = (1197250357500000000 : Int) * 30076715578353367961 := rfl
  have hBridge38 : ((q11EdgeS001G014082E0AtanReduced - ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082E0AtanReduced * ((q11EdgeS001G014082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082E0AtanDown_exact : rdn q11EdgeS001G014082E0AtanRatio = q11EdgeS001G014082E0AtanDown := by
  have hBridge1 : q11EdgeS001G014082E0AtanRatio = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hInt2 : 0 < (30076715578353367961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43767767328 : Int) * 30076715578353367961 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6419767637782221792 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((43767767328 : Int)+1) * 30076715578353367961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23656947940571146168 rfl
  have hBridge5 : (rdn q11EdgeS001G014082E0AtanRatio) = N3.frac (43767767328) 1099511627776 := root129_rdn_cert (43767767328 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43767767328 : Int) * 34359738368 = (1367742729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082E0AtanRatio) = q11EdgeS001G014082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082E0AtanUp_exact : rup q11EdgeS001G014082E0AtanRatio = q11EdgeS001G014082E0AtanUp := by
  have hBridge1 : q11EdgeS001G014082E0AtanRatio = N3.frac (1197250357500000000) (30076715578353367961) := rfl
  have hInt2 : 0 < (30076715578353367961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43767767329 : Int)-1) * 30076715578353367961 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6419767637782221791 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (43767767329 : Int) * 30076715578353367961 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23656947940571146169 rfl
  have hBridge5 : (rup q11EdgeS001G014082E0AtanRatio) = N3.frac (43767767329) 1099511627776 := root129_rup_cert (43767767329 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082E0AtanUp = N3.frac (43767767329) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43767767329 : Int) * 1099511627776 = (43767767329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082E0AtanRatio) = q11EdgeS001G014082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082E0AtanH0 : Rat := ((882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053 : Rat) / (385 * 2 ^ 350))
def q11EdgeS001G014082E0AtanH1 : Rat := ((747217244990838606481894498607624382895392123196561252757561506635642076489595227345321 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS001G014082E0AtanH2 : Rat := ((126560620239576053738382089288520991279698984172385981613000186893 : Rat) / (385 * 2 ^ 210))
def q11EdgeS001G014082E0AtanH3 : Rat := ((15312891392795457826738513617742511946338151 : Rat) / (77 * 2 ^ 140))
def q11EdgeS001G014082E0AtanH4 : Rat := ((12969671346336933030695 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G014082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082E0AtanP1 : Rat := ((1870720172732367441 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G014082E0AtanP2 : Rat := ((3499593964667818674925801772636888481 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G014082E0AtanP3 : Rat := ((6546761026076532350864822757352605221820480571032347121 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G014082E0AtanP4 : Rat := ((12247157917539421704079609845340764284932998987952193340958003601230487361 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G014082E0AtanP5 : Rat := ((22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G014082E0AtanP6 : Rat := ((42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G014082E0AtanH6_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 6 0 = q11EdgeS001G014082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082E0AtanH5_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 5 1 = q11EdgeS001G014082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1870720172732367441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH6)) = q11EdgeS001G014082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 5 0 q11EdgeS001G014082E0AtanH6 q11EdgeS001G014082E0AtanH5 q11EdgeS001G014082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86efb222c750cd03 : q11EdgeS001G014082E0AtanH4 = N3.frac (12969671346336933030695) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanH4_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 4 2 = q11EdgeS001G014082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH4 = N3.frac (12969671346336933030695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_86efb222c750cd03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870720172732367441 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-1870720172732367441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH5) = N3.frac (-1870720172732367441) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-1870720172732367441 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12969671346336933030695 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH5)) = N3.frac (12969671346336933030695) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12969671346336933030695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12969671346336933030695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH5)) = q11EdgeS001G014082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 4 1 q11EdgeS001G014082E0AtanH5 q11EdgeS001G014082E0AtanH4 q11EdgeS001G014082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96d319e38681334f : q11EdgeS001G014082E0AtanH3 = N3.frac (15312891392795457826738513617742511946338151) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanH3_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 3 3 = q11EdgeS001G014082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH3 = N3.frac (15312891392795457826738513617742511946338151) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_96d319e38681334f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH4 = N3.frac (12969671346336933030695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_86efb222c750cd03
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1870720172732367441 : Int) * (12969671346336933030695 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-2695847313477940438184670671890941289055 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH4) = N3.frac (-2695847313477940438184670671890941289055) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-2695847313477940438184670671890941289055 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15312891392795457826738513617742511946338151 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH4)) = N3.frac (15312891392795457826738513617742511946338151) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15312891392795457826738513617742511946338151 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15312891392795457826738513617742511946338151 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH4)) = q11EdgeS001G014082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 3 2 q11EdgeS001G014082E0AtanH4 q11EdgeS001G014082E0AtanH3 q11EdgeS001G014082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0ec316e2d52c911 : q11EdgeS001G014082E0AtanH2 = N3.frac (126560620239576053738382089288520991279698984172385981613000186893) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanH2_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 2 4 = q11EdgeS001G014082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH2 = N3.frac (126560620239576053738382089288520991279698984172385981613000186893) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e0ec316e2d52c911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH3 = N3.frac (15312891392795457826738513617742511946338151) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_96d319e38681334f
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1870720172732367441 : Int) * (15312891392795457826738513617742511946338151 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-28646134831362301510107553678999520794335496279933572968541591 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH3) = N3.frac (-28646134831362301510107553678999520794335496279933572968541591) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-28646134831362301510107553678999520794335496279933572968541591 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126560620239576053738382089288520991279698984172385981613000186893 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH3)) = N3.frac (126560620239576053738382089288520991279698984172385981613000186893) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126560620239576053738382089288520991279698984172385981613000186893 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126560620239576053738382089288520991279698984172385981613000186893 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH3)) = q11EdgeS001G014082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 2 3 q11EdgeS001G014082E0AtanH3 q11EdgeS001G014082E0AtanH2 q11EdgeS001G014082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd015df161ce9eb4 : q11EdgeS001G014082E0AtanH1 = N3.frac (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanH1_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 1 5 = q11EdgeS001G014082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH1 = N3.frac (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_fd015df161ce9eb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH2 = N3.frac (126560620239576053738382089288520991279698984172385981613000186893) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e0ec316e2d52c911
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1870720172732367441 : Int) * (126560620239576053738382089288520991279698984172385981613000186893 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-236759505355695274032778506476798720644836612837487641462090371278691104803348150813 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH2) = N3.frac (-236759505355695274032778506476798720644836612837487641462090371278691104803348150813) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-236759505355695274032778506476798720644836612837487641462090371278691104803348150813 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH2)) = N3.frac (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH2)) = q11EdgeS001G014082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 1 4 q11EdgeS001G014082E0AtanH2 q11EdgeS001G014082E0AtanH1 q11EdgeS001G014082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_13017137bf775ca4 : q11EdgeS001G014082E0AtanH0 = N3.frac (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanH0_exact : hsum (-q11EdgeS001G014082E0AtanDown ^ 2) 0 6 = q11EdgeS001G014082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge8 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (-1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082E0AtanH0 = N3.frac (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_13017137bf775ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082E0AtanH1 = N3.frac (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_fd015df161ce9eb4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1870720172732367441 : Int) * (747217244990838606481894498607624382895392123196561252757561506635642076489595227345321 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-465944791205955105975686843331419977619568581034672918841394413558605666891967482286809708097305988031187 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH1) = N3.frac (-465944791205955105975686843331419977619568581034672918841394413558605666891967482286809708097305988031187) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-465944791205955105975686843331419977619568581034672918841394413558605666891967482286809708097305988031187 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH1)) = N3.frac (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082E0AtanDown ^ 2)) * q11EdgeS001G014082E0AtanH1)) = q11EdgeS001G014082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082E0AtanDown ^ 2) 0 5 q11EdgeS001G014082E0AtanH1 q11EdgeS001G014082E0AtanH0 q11EdgeS001G014082E0AtanH1_exact hBridge33
theorem q11EdgeS001G014082E0AtanP0_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_660b8942b9386f27 : q11EdgeS001G014082E0AtanP1 = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP1_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP1 = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_660b8942b9386f27
  have hBridge2 : q11EdgeS001G014082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP0 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1870720172732367441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (1870720172732367441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP0 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 0 q11EdgeS001G014082E0AtanP0 q11EdgeS001G014082E0AtanP1 q11EdgeS001G014082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_296c908c2bf8e262 : q11EdgeS001G014082E0AtanP2 = N3.frac (3499593964667818674925801772636888481) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP2_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP2 = N3.frac (3499593964667818674925801772636888481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_296c908c2bf8e262
  have hBridge2 : q11EdgeS001G014082E0AtanP1 = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_660b8942b9386f27
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1870720172732367441 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (3499593964667818674925801772636888481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP1 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (3499593964667818674925801772636888481) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3499593964667818674925801772636888481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (3499593964667818674925801772636888481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP1 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 1 q11EdgeS001G014082E0AtanP1 q11EdgeS001G014082E0AtanP2 q11EdgeS001G014082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_869e1e490807f008 : q11EdgeS001G014082E0AtanP3 = N3.frac (6546761026076532350864822757352605221820480571032347121) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP3_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP3 = N3.frac (6546761026076532350864822757352605221820480571032347121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_869e1e490807f008
  have hBridge2 : q11EdgeS001G014082E0AtanP2 = N3.frac (3499593964667818674925801772636888481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_296c908c2bf8e262
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3499593964667818674925801772636888481 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (6546761026076532350864822757352605221820480571032347121 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP2 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (6546761026076532350864822757352605221820480571032347121) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6546761026076532350864822757352605221820480571032347121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (6546761026076532350864822757352605221820480571032347121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP2 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 2 q11EdgeS001G014082E0AtanP2 q11EdgeS001G014082E0AtanP3 q11EdgeS001G014082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91d77a0756ddcc5b : q11EdgeS001G014082E0AtanP4 = N3.frac (12247157917539421704079609845340764284932998987952193340958003601230487361) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP4_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP4 = N3.frac (12247157917539421704079609845340764284932998987952193340958003601230487361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_91d77a0756ddcc5b
  have hBridge2 : q11EdgeS001G014082E0AtanP3 = N3.frac (6546761026076532350864822757352605221820480571032347121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_869e1e490807f008
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6546761026076532350864822757352605221820480571032347121 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (12247157917539421704079609845340764284932998987952193340958003601230487361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP3 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (12247157917539421704079609845340764284932998987952193340958003601230487361) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12247157917539421704079609845340764284932998987952193340958003601230487361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (12247157917539421704079609845340764284932998987952193340958003601230487361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP3 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 3 q11EdgeS001G014082E0AtanP3 q11EdgeS001G014082E0AtanP4 q11EdgeS001G014082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01f05a6c15e7ef81 : q11EdgeS001G014082E0AtanP5 = N3.frac (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP5_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP5 = N3.frac (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_01f05a6c15e7ef81
  have hBridge2 : q11EdgeS001G014082E0AtanP4 = N3.frac (12247157917539421704079609845340764284932998987952193340958003601230487361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_91d77a0756ddcc5b
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12247157917539421704079609845340764284932998987952193340958003601230487361 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP4 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP4 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 4 q11EdgeS001G014082E0AtanP4 q11EdgeS001G014082E0AtanP5 q11EdgeS001G014082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8ee7f2bc3beb64d7 : q11EdgeS001G014082E0AtanP6 = N3.frac (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanP6_exact : (q11EdgeS001G014082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G014082E0AtanP6 = N3.frac (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8ee7f2bc3beb64d7
  have hBridge2 : q11EdgeS001G014082E0AtanP5 = N3.frac (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_01f05a6c15e7ef81
  have hBridge3 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1367742729 : Int) * (1367742729 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (1870720172732367441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082E0AtanDown ^ 2) = (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanDown) := pow_two q11EdgeS001G014082E0AtanDown
  have hBridge10 : (q11EdgeS001G014082E0AtanDown ^ 2) = N3.frac (1870720172732367441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22911005374979928490627576121605411084431938187558328379836348809125170313515702571758413201 : Int) * (1870720172732367441 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082E0AtanP5 * (q11EdgeS001G014082E0AtanDown ^ 2)) = N3.frac (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082E0AtanP5 * (q11EdgeS001G014082E0AtanDown ^ 2)) = q11EdgeS001G014082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082E0AtanDown ^ 2) 5 q11EdgeS001G014082E0AtanP5 q11EdgeS001G014082E0AtanP6 q11EdgeS001G014082E0AtanP5_exact hBridge19
def q11EdgeS001G014082E0AtanSeries : QI := ⟨((18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Rat) / (5005 * 2 ^ 455)), ((18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G014082E0AtanShifted : QI := ⟨((18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Rat) / (5005 * 2 ^ 455)), ((18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G014082E0AtanPositive : QI := ⟨((13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Rat) / (95462799072265625 * 2 ^ 455)), ((13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS001G014082E0AtanValue : QI := ⟨((841682077235 : Rat) / 549755813888), ((210420519309 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_35003569ff0fd67a : q11EdgeS001G014082E0AtanSeries.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_453a28787ef5a392 : q11EdgeS001G014082E0AtanSeries.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanSeries_exact : atser q11EdgeS001G014082E0AtanRatio = q11EdgeS001G014082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082E0AtanRatio q11EdgeS001G014082E0AtanDown q11EdgeS001G014082E0AtanUp q11EdgeS001G014082E0AtanH0 q11EdgeS001G014082E0AtanP6 q11EdgeS001G014082E0AtanSeries
    q11EdgeS001G014082E0AtanDown_exact q11EdgeS001G014082E0AtanUp_exact q11EdgeS001G014082E0AtanH0_exact q11EdgeS001G014082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0AtanDown = N3.frac (1367742729) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G014082E0AtanUp = N3.frac (43767767329) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082E0AtanH0 = N3.frac (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_13017137bf775ca4
  have hBridge7 : q11EdgeS001G014082E0AtanP6 = N3.frac (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_8ee7f2bc3beb64d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1367742729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1367742729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1367742729 : Int) * (882531022364971576864190357847972052229057952248753559720130308750406701627174683624670333239301083335499053 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (1207075388956626258547660982418471861831502256707861880620075504725893841943440642340518213310061073773951897327135637 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) = N3.frac (1207075388956626258547660982418471861831502256707861880620075504725893841943440642340518213310061073773951897327135637) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1367742729 : Int) * (42860079932554650699745815245196677948212081656180937835852206769837056554551787470939403891617618518236988641 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) = N3.frac (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat)) = N3.frac (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1207075388956626258547660982418471861831502256707861880620075504725893841943440642340518213310061073773951897327135637 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) - ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat))) = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1207075388956626258547660982418471861831502256707861880620075504725893841943440642340518213310061073773951897327135637 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (58621562692110433889712100949795108438621713235195755633387851328049210617249999167330668472354301776614395112583341289 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (18525820167093239444233751934339239346335016478056672473811079982486513878785795982286459248440177684395762902393929789601043926184523170409 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) + ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat))) = N3.frac (18525820167093239444233751934339239346335016478056672473811079982486513878785795982286459248440177684395762902393929789601043926184523170409) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43767767329 : Int) * 34359738368 - (1367742729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G014082E0AtanUp - q11EdgeS001G014082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((18525820167093239444233751934339239346335016478056672473811079982486513878785795982286459248440177684395762902393929789601043926184523170409 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) + ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G014082E0AtanUp - q11EdgeS001G014082E0AtanDown)) = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082E0AtanSeries.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_35003569ff0fd67a
  have hBridge52 : q11EdgeS001G014082E0AtanSeries.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_453a28787ef5a392
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) - ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat))) = q11EdgeS001G014082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanH0) + ((q11EdgeS001G014082E0AtanDown * q11EdgeS001G014082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G014082E0AtanUp - q11EdgeS001G014082E0AtanDown)) = q11EdgeS001G014082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_692d67f0d1599460 : q11EdgeS001G014082E0AtanShifted.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1df1c31820898fd : q11EdgeS001G014082E0AtanShifted.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanShifted_exact : atanS q11EdgeS001G014082E0AtanReduced = q11EdgeS001G014082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082E0AtanReduced q11EdgeS001G014082E0AtanRatio q11EdgeS001G014082E0AtanIndex q11EdgeS001G014082E0AtanSeries q11EdgeS001G014082E0AtanShifted
    q11EdgeS001G014082E0AtanIndex_exact q11EdgeS001G014082E0AtanRatio_exact q11EdgeS001G014082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0AtanSeries.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_35003569ff0fd67a
  have hBridge5 : q11EdgeS001G014082E0AtanSeries.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_453a28787ef5a392
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082E0AtanSeries.lo) = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082E0AtanSeries.hi) = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082E0AtanShifted.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_692d67f0d1599460
  have hBridge17 : q11EdgeS001G014082E0AtanShifted.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e1df1c31820898fd
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082E0AtanSeries.lo) = q11EdgeS001G014082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082E0AtanSeries.hi) = q11EdgeS001G014082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dbef09f3e59ef2eb : q11EdgeS001G014082E0AtanPositive.lo = N3.frac (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaa187c0e39b2ab1 : q11EdgeS001G014082E0AtanPositive.hi = N3.frac (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082E0AtanPositive_exact : atanP q11EdgeS001G014082E0AtanMagnitude = q11EdgeS001G014082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082E0AtanMagnitude q11EdgeS001G014082E0AtanReduced q11EdgeS001G014082E0AtanShifted q11EdgeS001G014082E0AtanPositive
    q11EdgeS001G014082E0AtanReduced_exact q11EdgeS001G014082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0AtanMagnitude = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (30076715578353367961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28879465220853367960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082E0AtanShifted.lo = N3.frac (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_692d67f0d1599460
  have hBridge24 : q11EdgeS001G014082E0AtanShifted.hi = N3.frac (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e1df1c31820898fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (18525820167516738340079536796771794369273130917012341649905317102809031282990391308384089749029626900171862102478690623672754890448561734249 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082E0AtanShifted.hi) = N3.frac (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (18525820167093239399095148661414205251256698746714438976072360791385782041077150459688567073157678325551148178681117421607959689495350377879 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082E0AtanShifted.lo) = N3.frac (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082E0AtanPositive.lo = N3.frac (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dbef09f3e59ef2eb
  have hBridge46 : q11EdgeS001G014082E0AtanPositive.hi = N3.frac (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_eaa187c0e39b2ab1
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082E0AtanShifted.hi) = q11EdgeS001G014082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082E0AtanShifted.lo) = q11EdgeS001G014082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082E0AtanValue_exact : atanI q11EdgeS001G014082E0AtanArgument = q11EdgeS001G014082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082E0AtanArgument q11EdgeS001G014082E0AtanMagnitude q11EdgeS001G014082E0AtanPositive q11EdgeS001G014082E0AtanValue
    q11EdgeS001G014082E0AtanMagnitude_exact q11EdgeS001G014082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0AtanArgument = N3.frac (30076715578353367961) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (30076715578353367961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30076715578353367961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082E0AtanPositive.lo = N3.frac (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_dbef09f3e59ef2eb
  have hBridge10 : q11EdgeS001G014082E0AtanPositive.hi = N3.frac (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_eaa187c0e39b2ab1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1683364154470 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6379709736208564075370610262693616786322557698383100847371494057681073742068569349096852797306330915953363340243809071916905043518439854626028367867019264 rfl
  have hInt13 : (13597542967314194464271177360208192178457799600890943247810232976614094586190829828179231695046968611066655992330170696542020607630503963430100098643948539 : Int) * 1099511627776 < ((1683364154470 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2501705827999230082830966051953508932525037541460714806214586134943681231094410646624793220326448980608200186707758849365664978823396945373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS001G014082E0AtanPositive.lo) = N3.frac (1683364154470) 1099511627776 := root129_rdn_cert (1683364154470 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1683364154472 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6379710731659783805369487282263252827754576091729772963043628213231189313781296913355190403497508129818511283279803097899376506741301449234896705235714047 rfl
  have hInt17 : (13597542967322272065576425581358042587199255178583447344762185726209295438634656699187359793411928037996495490801314431574465174551020991810049630884563973 : Int) * 1099511627776 ≤ (1683364154472 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2501704832548010352832089032383872891093019148114042690542451979393565659381683082366455614135271766743052243671764823383193515600535350765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS001G014082E0AtanPositive.hi) = N3.frac (1683364154472) 1099511627776 := root129_rup_cert (1683364154472 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082E0AtanValue.lo = N3.frac (841682077235) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082E0AtanValue.hi = N3.frac (210420519309) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683364154470 : Int) * 549755813888 = (841682077235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082E0AtanPositive.lo) = q11EdgeS001G014082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683364154472 : Int) * 137438953472 = (210420519309 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082E0AtanPositive.hi) = q11EdgeS001G014082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082E0 : EV := ⟨⟨((-163710893421 : Rat) / 1099511627776), ((-163710893147 : Rat) / 1099511627776)⟩, ⟨((1928689591153 : Rat) / 2199023255552), ((482172397845 : Rat) / 549755813888)⟩, ⟨((841682077235 : Rat) / 549755813888), ((210420519309 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G014082E0AtU_exact : edge q11EdgeS001G014082E0U q11EdgeS001G014082Y = q11EdgeS001G014082E0 := by
  refine q11Edge082_exact q11EdgeS001G014082E0U q11EdgeS001G014082Y q11EdgeS001G014082E0LogArgument q11EdgeS001G014082E0AtanArgument q11EdgeS001G014082E0LogValue q11EdgeS001G014082E0AtanValue q11EdgeS001G014082E0
    q11EdgeS001G014082E0LogArgument_exact q11EdgeS001G014082E0AtanArgument_exact q11EdgeS001G014082E0LogValue_exact q11EdgeS001G014082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082E0U = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (30076715578353367961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30076715578353367961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082E0LogValue.lo = N3.frac (1928689591153) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082E0LogValue.hi = N3.frac (482172397845) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928689591153 : Int) * (2199023255552 : Int) = (1928689591153 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) = N3.frac (1928689591153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482172397845 : Int) * (549755813888 : Int) = (482172397845 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) = N3.frac (482172397845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082E0AtanValue.lo = N3.frac (841682077235) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082E0AtanValue.hi = N3.frac (210420519309) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928689591153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270333664399 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270333664399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30076715578353367961 : Int) * (-270333664399 : Int) * (27535876710258736664034672640000 : Int) = (-8130748735382754563400332920439 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) - (1 : Rat))) = N3.frac (-8130748735382754563400332920439) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (841682077235 : Int) * (43024807359779276037554176 : Int) = (6298151049193414759453125 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.lo) = N3.frac (6298151049193414759453125) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8130748735382754563400332920439 : Int) * 43024807359779276037554176 + (6298151049193414759453125 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-4099932063898969117350332920439 : Int) * 27535876710258736664034672640000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.lo)) = N3.frac (-4099932063898969117350332920439) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482172397845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67583416043 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67583416043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30076715578353367961 : Int) * (-67583416043 : Int) * (6883969177564684166008668160000 : Int) = (-2032687182138835031778529598323 : Int) * 12521866988326445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) - (1 : Rat))) = N3.frac (-2032687182138835031778529598323) (6883969177564684166008668160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (210420519309 : Int) * (10756201839944819009388544 : Int) = (1574537762300224393546875 : Int) * 2504373397665289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.hi) = N3.frac (1574537762300224393546875) (10756201839944819009388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6883969177564684166008668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2032687182138835031778529598323 : Int) * 10756201839944819009388544 + (1574537762300224393546875 : Int) * 6883969177564684166008668160000) * (6883969177564684166008668160000 : Int) = (-1024983014266691419908529598323 : Int) * 6883969177564684166008668160000 * 10756201839944819009388544 := rfl
  have hBridge77 : ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.hi)) = N3.frac (-1024983014266691419908529598323) (6883969177564684166008668160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-163710893421 : Int) * 27535876710258736664034672640000 ≤ (-4099932063898969117350332920439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18393355913666863008259910926336 rfl
  have hInt80 : (-4099932063898969117350332920439 : Int) * 1099511627776 < ((-163710893421 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9142520796591873655774761713663 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.lo))) = N3.frac (-163710893421) 1099511627776 := root129_rdn_cert (-163710893421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6883969177564684166008668160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-163710893147 : Int)-1) * 6883969177564684166008668160000 < (-1024983014266691419908529598323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3296534278292455104752597860351 rfl
  have hInt84 : (-1024983014266691419908529598323 : Int) * 1099511627776 ≤ (-163710893147 : Int) * 6883969177564684166008668160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3587434899272229061256070299648 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.hi))) = N3.frac (-163710893147) 1099511627776 := root129_rup_cert (-163710893147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082E0.g.lo = N3.frac (-163710893421) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-163710893421 : Int) * 1099511627776 = (-163710893421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.lo))) = q11EdgeS001G014082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082E0.g.hi = N3.frac (-163710893147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-163710893147 : Int) * 1099511627776 = (-163710893147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082E0AtanValue.hi))) = q11EdgeS001G014082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082E0.l.lo = N3.frac (1928689591153) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928689591153 : Int) * 2199023255552 = (1928689591153 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.lo) = q11EdgeS001G014082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082E0.l.hi = N3.frac (482172397845) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482172397845 : Int) * 549755813888 = (482172397845 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082E0LogValue.hi) = q11EdgeS001G014082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082E0.a.lo = N3.frac (841682077235) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841682077235 : Int) * 549755813888 = (841682077235 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082E0AtanValue.lo = q11EdgeS001G014082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082E0.a.hi = N3.frac (210420519309) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210420519309 : Int) * 137438953472 = (210420519309 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G014082E0AtanValue.hi = q11EdgeS001G014082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082E0_exact : edge (q11EdgeS001G014082X) q11EdgeS001G014082Y = q11EdgeS001G014082E0 := by
  rw [q11EdgeS001G014082E0U_exact]
  exact q11EdgeS001G014082E0AtU_exact

end Li2Lean.P0.Q11Data
end
