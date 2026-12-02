/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082P05U : Rat := ((59819599845595064197 : Rat) / 39063195136953702500)
def q11EdgeS000G005082P05LogArgument : Rat := ((3578526922862855750203372225328551254809 : Rat) / 1525933214307723392215291628458506250000)
def q11EdgeS000G005082P05AtanArgument : Rat := ((59819599845595064197 : Rat) / 377355503125000000)
theorem q11EdgeS000G005082P05U_exact : q11EdgeS000G005082X - pinnedEdge 5 = q11EdgeS000G005082P05U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (28 : Int) * 78126390273907405000) * (39063195136953702500 : Int) = (59819599845595064197 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 5) = N3.frac (59819599845595064197) (39063195136953702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P05U = N3.frac (59819599845595064197) (39063195136953702500) := rfl
  have hInt9 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59819599845595064197 : Int) * 39063195136953702500 = (59819599845595064197 : Int) * 39063195136953702500 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 5) = q11EdgeS000G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P05LogArgument_exact : q11EdgeS000G005082P05U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P05LogArgument := by
  have hBridge1 : q11EdgeS000G005082P05U = N3.frac (59819599845595064197) (39063195136953702500) := rfl
  have hInt2 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59819599845595064197 : Int) * (59819599845595064197 : Int) * (1525933214307723392215291628458506250000 : Int) = (3578384525687117028318606600328551254809 : Int) * 39063195136953702500 * 39063195136953702500 := rfl
  have hBridge6 : (q11EdgeS000G005082P05U * q11EdgeS000G005082P05U) = N3.frac (3578384525687117028318606600328551254809) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05U ^ 2) = (q11EdgeS000G005082P05U * q11EdgeS000G005082P05U) := pow_two q11EdgeS000G005082P05U
  have hBridge8 : (q11EdgeS000G005082P05U ^ 2) = N3.frac (3578384525687117028318606600328551254809) (1525933214307723392215291628458506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3578384525687117028318606600328551254809 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 1525933214307723392215291628458506250000) * (1525933214307723392215291628458506250000 : Int) = (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P05U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P05LogArgument = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := rfl
  have hInt23 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 = (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P05U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P05AtanArgument_exact : q11EdgeS000G005082P05U / q11EdgeS000G005082Y = q11EdgeS000G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P05U = N3.frac (59819599845595064197) (39063195136953702500) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59819599845595064197 : Int) * 15625278054781481 * (377355503125000000 : Int) = (59819599845595064197 : Int) * 39063195136953702500 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P05U / q11EdgeS000G005082Y) = N3.frac (59819599845595064197) (377355503125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P05AtanArgument = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hInt10 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59819599845595064197 : Int) * 377355503125000000 = (59819599845595064197 : Int) * 377355503125000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P05U / q11EdgeS000G005082Y) = q11EdgeS000G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P05LogK : Int := 1
def q11EdgeS000G005082P05LogDown : Rat := ((1289254315033 : Rat) / 1099511627776)
def q11EdgeS000G005082P05LogUp : Rat := ((644627157517 : Rat) / 549755813888)
def q11EdgeS000G005082P05LogY : Rat := ((189742687257 : Rat) / 2388765942809)
theorem q11EdgeS000G005082P05LogK_exact : logRed q11EdgeS000G005082P05LogArgument = q11EdgeS000G005082P05LogK := by
  have hBridge1 : q11EdgeS000G005082P05LogArgument = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := rfl
  have hInt2 : (1525933214307723392215291628458506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-424012029173078224463442141882807091911 : Int) * 3578526922862855750203372225328551254809 + (994367543603111379522957894948108563479 : Int) * 1525933214307723392215291628458506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P05LogArgument.num = (3578526922862855750203372225328551254809 : Int) ∧ q11EdgeS000G005082P05LogArgument.den = (1525933214307723392215291628458506250000 : Nat) := N3.canonical hInt2 (-424012029173078224463442141882807091911) (994367543603111379522957894948108563479) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3578526922862855750203372225328551254809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3578526922862855750203372225328551254809 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3578526922862855750203372225328551254809 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1525933214307723392215291628458506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1525933214307723392215291628458506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1525933214307723392215291628458506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3051866428615446784430583256917012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3578526922862855750203372225328551254809 : Int) * 1 * (3051866428615446784430583256917012500000 : Int) = (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P05LogArgument / pow2z (1 : Int)) = N3.frac (3578526922862855750203372225328551254809) (3051866428615446784430583256917012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3051866428615446784430583256917012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3051866428615446784430583256917012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3578526922862855750203372225328551254809 : Int) * 3 ≤ (4 : Int) * 3051866428615446784430583256917012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1471884945873219887112216351682396235573 rfl
  have hBridge42 : (q11EdgeS000G005082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3051866428615446784430583256917012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3051866428615446784430583256917012499999 rfl
  have hInt45 : (2 : Int) * 3051866428615446784430583256917012500000 ≤ (3578526922862855750203372225328551254809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4631847911357673681748950162151628764427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3578526922862855750203372225328551254809 : Int) - (Nat.log2 1525933214307723392215291628458506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G005082P05LogDown_exact : rdn (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK) = q11EdgeS000G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogArgument = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := rfl
  have hInt10 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3051866428615446784430583256917012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3578526922862855750203372225328551254809 : Int) * 1 * (3051866428615446784430583256917012500000 : Int) = (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK) = N3.frac (3578526922862855750203372225328551254809) (3051866428615446784430583256917012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3051866428615446784430583256917012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289254315033 : Int) * 3051866428615446784430583256917012500000 ≤ (3578526922862855750203372225328551254809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363081289677412682201636570692025474784 rfl
  have hInt18 : (3578526922862855750203372225328551254809 : Int) * 1099511627776 < ((1289254315033 : Int)+1) * 3051866428615446784430583256917012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2688785138938034102228946686224987025215 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK)) = N3.frac (1289254315033) 1099511627776 := root129_rdn_cert (1289254315033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P05LogDown = N3.frac (1289254315033) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289254315033 : Int) * 1099511627776 = (1289254315033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK)) = q11EdgeS000G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P05LogUp_exact : rup (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK) = q11EdgeS000G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogArgument = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := rfl
  have hInt10 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3051866428615446784430583256917012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3578526922862855750203372225328551254809 : Int) * 1 * (3051866428615446784430583256917012500000 : Int) = (3578526922862855750203372225328551254809 : Int) * 1525933214307723392215291628458506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK) = N3.frac (3578526922862855750203372225328551254809) (3051866428615446784430583256917012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3051866428615446784430583256917012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289254315034 : Int)-1) * 3051866428615446784430583256917012500000 < (3578526922862855750203372225328551254809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363081289677412682201636570692025474783 rfl
  have hInt18 : (3578526922862855750203372225328551254809 : Int) * 1099511627776 ≤ (1289254315034 : Int) * 3051866428615446784430583256917012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2688785138938034102228946686224987025216 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK)) = N3.frac (1289254315034) 1099511627776 := root129_rup_cert (1289254315034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P05LogUp = N3.frac (644627157517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289254315034 : Int) * 549755813888 = (644627157517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P05LogArgument / pow2z q11EdgeS000G005082P05LogK)) = q11EdgeS000G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P05LogY_exact : logCoordinate q11EdgeS000G005082P05LogDown = q11EdgeS000G005082P05LogY := by
  have hBridge1 : q11EdgeS000G005082P05LogDown = N3.frac (1289254315033) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289254315033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189742687257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P05LogDown - (1 : Rat)) = N3.frac (189742687257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289254315033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388765942809 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P05LogDown + (1 : Rat)) = N3.frac (2388765942809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189742687257 : Int) * 1099511627776 * (2388765942809 : Int) = (189742687257 : Int) * 1099511627776 * (2388765942809 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P05LogDown - (1 : Rat)) / (q11EdgeS000G005082P05LogDown + (1 : Rat))) = N3.frac (189742687257) (2388765942809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P05LogDown = ((q11EdgeS000G005082P05LogDown - (1 : Rat)) / (q11EdgeS000G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P05LogDown = N3.frac (189742687257) (2388765942809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt23 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189742687257 : Int) * 2388765942809 = (189742687257 : Int) * 2388765942809 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P05LogDown = q11EdgeS000G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P05LogH0 : Rat := ((2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172 : Rat) / 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385)
def q11EdgeS000G005082P05LogH1 : Rat := ((409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089 : Rat) / 1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755)
def q11EdgeS000G005082P05LogH2 : Rat := ((14371256746349677829521914614073690774683294165596869484571197138753978958432 : Rat) / 71532321702479917799388407208491301326517424391740796376385072913324518136785)
def q11EdgeS000G005082P05LogH3 : Rat := ((359934940756957690938516794780474300705027903400535 : Rat) / 2507177718463040355718134690430359599574820409754797)
def q11EdgeS000G005082P05LogH4 : Rat := ((63092250611073446638571732 : Rat) / 564914070222892895222237619)
def q11EdgeS000G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P05LogP1 : Rat := ((36002287367507710184049 : Rat) / 5706202729524170658810481)
def q11EdgeS000G005082P05LogP2 : Rat := ((1296164695692605248579826884848953069454034401 : Rat) / 32560749590429095528806944031563111682789875451361)
def q11EdgeS000G005082P05LogP3 : Rat := ((46664893849943357272471304835729194099156076594763183452677287469649 : Rat) / 185798238188259526751658200541535847601343959459067003575026163411232514641)
def q11EdgeS000G005082P05LogP4 : Rat := ((1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801 : Rat) / 1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321)
def q11EdgeS000G005082P05LogP5 : Rat := ((60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249 : Rat) / 6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401)
def q11EdgeS000G005082P05LogP6 : Rat := ((2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201 : Rat) / 34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881)
theorem q11EdgeS000G005082P05LogH6_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 6 0 = q11EdgeS000G005082P05LogH6 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P05LogH5_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 5 1 = q11EdgeS000G005082P05LogH5 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706202729524170658810481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH6)) = q11EdgeS000G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 5 0 q11EdgeS000G005082P05LogH6 q11EdgeS000G005082P05LogH5 q11EdgeS000G005082P05LogH6_exact hBridge32
theorem q11EdgeS000G005082P05LogH4_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 4 2 = q11EdgeS000G005082P05LogH4 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH4 = N3.frac (63092250611073446638571732) (564914070222892895222237619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62768230024765877246915291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (1 : Int) * (62768230024765877246915291 : Int) = (36002287367507710184049 : Int) * 5706202729524170658810481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH5) = N3.frac (36002287367507710184049) (62768230024765877246915291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62768230024765877246915291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564914070222892895222237619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62768230024765877246915291 + (36002287367507710184049 : Int) * 9) * (564914070222892895222237619 : Int) = (63092250611073446638571732 : Int) * 9 * 62768230024765877246915291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH5)) = N3.frac (63092250611073446638571732) (564914070222892895222237619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564914070222892895222237619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564914070222892895222237619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63092250611073446638571732 : Int) * 564914070222892895222237619 = (63092250611073446638571732 : Int) * 564914070222892895222237619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH5)) = q11EdgeS000G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 4 1 q11EdgeS000G005082P05LogH5 q11EdgeS000G005082P05LogH4 q11EdgeS000G005082P05LogH5_exact hBridge32
theorem q11EdgeS000G005082P05LogH3_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 3 3 = q11EdgeS000G005082P05LogH3 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH3 = N3.frac (359934940756957690938516794780474300705027903400535) (2507177718463040355718134690430359599574820409754797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH4 = N3.frac (63092250611073446638571732) (564914070222892895222237619) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564914070222892895222237619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358168245494720050816876384347194228510688629964971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (63092250611073446638571732 : Int) * (358168245494720050816876384347194228510688629964971 : Int) = (252385037462520017377201490468581742048467633652 : Int) * 5706202729524170658810481 * 564914070222892895222237619 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH4) = N3.frac (252385037462520017377201490468581742048467633652) (358168245494720050816876384347194228510688629964971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358168245494720050816876384347194228510688629964971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2507177718463040355718134690430359599574820409754797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358168245494720050816876384347194228510688629964971 + (252385037462520017377201490468581742048467633652 : Int) * 7) * (2507177718463040355718134690430359599574820409754797 : Int) = (359934940756957690938516794780474300705027903400535 : Int) * 7 * 358168245494720050816876384347194228510688629964971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH4)) = N3.frac (359934940756957690938516794780474300705027903400535) (2507177718463040355718134690430359599574820409754797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2507177718463040355718134690430359599574820409754797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2507177718463040355718134690430359599574820409754797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359934940756957690938516794780474300705027903400535 : Int) * 2507177718463040355718134690430359599574820409754797 = (359934940756957690938516794780474300705027903400535 : Int) * 2507177718463040355718134690430359599574820409754797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH4)) = q11EdgeS000G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 3 2 q11EdgeS000G005082P05LogH4 q11EdgeS000G005082P05LogH3 q11EdgeS000G005082P05LogH4_exact hBridge32
theorem q11EdgeS000G005082P05LogH2_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 2 4 = q11EdgeS000G005082P05LogH2 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH2 = N3.frac (14371256746349677829521914614073690774683294165596869484571197138753978958432) (71532321702479917799388407208491301326517424391740796376385072913324518136785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH3 = N3.frac (359934940756957690938516794780474300705027903400535) (2507177718463040355718134690430359599574820409754797) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2507177718463040355718134690430359599574820409754797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14306464340495983559877681441698260265303484878348159275277014582664903627357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (359934940756957690938516794780474300705027903400535 : Int) * (14306464340495983559877681441698260265303484878348159275277014582664903627357 : Int) = (12958481170738853928846634475086101875961857449742041858836511217815066215 : Int) * 5706202729524170658810481 * 2507177718463040355718134690430359599574820409754797 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH3) = N3.frac (12958481170738853928846634475086101875961857449742041858836511217815066215) (14306464340495983559877681441698260265303484878348159275277014582664903627357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14306464340495983559877681441698260265303484878348159275277014582664903627357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71532321702479917799388407208491301326517424391740796376385072913324518136785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14306464340495983559877681441698260265303484878348159275277014582664903627357 + (12958481170738853928846634475086101875961857449742041858836511217815066215 : Int) * 5) * (71532321702479917799388407208491301326517424391740796376385072913324518136785 : Int) = (14371256746349677829521914614073690774683294165596869484571197138753978958432 : Int) * 5 * 14306464340495983559877681441698260265303484878348159275277014582664903627357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH3)) = N3.frac (14371256746349677829521914614073690774683294165596869484571197138753978958432) (71532321702479917799388407208491301326517424391740796376385072913324518136785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71532321702479917799388407208491301326517424391740796376385072913324518136785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71532321702479917799388407208491301326517424391740796376385072913324518136785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14371256746349677829521914614073690774683294165596869484571197138753978958432 : Int) * 71532321702479917799388407208491301326517424391740796376385072913324518136785 = (14371256746349677829521914614073690774683294165596869484571197138753978958432 : Int) * 71532321702479917799388407208491301326517424391740796376385072913324518136785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH3)) = q11EdgeS000G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 2 3 q11EdgeS000G005082P05LogH3 q11EdgeS000G005082P05LogH2 q11EdgeS000G005082P05LogH3_exact hBridge32
theorem q11EdgeS000G005082P05LogH1_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 1 5 = q11EdgeS000G005082P05LogH1 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH1 = N3.frac (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089) (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH2 = N3.frac (14371256746349677829521914614073690774683294165596869484571197138753978958432) (71532321702479917799388407208491301326517424391740796376385072913324518136785) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71532321702479917799388407208491301326517424391740796376385072913324518136785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (14371256746349677829521914614073690774683294165596869484571197138753978958432 : Int) * (408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585 : Int) = (517398115214314962894021433999656343898835021312876148929626206650578797041301256576060584040451168 : Int) * 5706202729524170658810481 * 71532321702479917799388407208491301326517424391740796376385072913324518136785 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH2) = N3.frac (517398115214314962894021433999656343898835021312876148929626206650578797041301256576060584040451168) (408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585 + (517398115214314962894021433999656343898835021312876148929626206650578797041301256576060584040451168 : Int) * 3) * (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 : Int) = (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089 : Int) * 3 * 408177929347891977207597970114495295264147991396544646925863005853372597573016802205420696238549643585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH2)) = N3.frac (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089) (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089 : Int) * 1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 = (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089 : Int) * 1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH2)) = q11EdgeS000G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 1 4 q11EdgeS000G005082P05LogH2 q11EdgeS000G005082P05LogH1 q11EdgeS000G005082P05LogH2_exact hBridge32
theorem q11EdgeS000G005082P05LogH0_exact : hsum (q11EdgeS000G005082P05LogY ^ 2) 0 6 = q11EdgeS000G005082P05LogH0 := by
  have hBridge1 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt2 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge6 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge8 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P05LogH0 = N3.frac (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172) (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P05LogH1 = N3.frac (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089) (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755) := rfl
  have hInt19 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36002287367507710184049 : Int) * (409730123693534922096280034416494264295844496460483275372651884473324333964140705975148877990670997089 : Int) * (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) = (4917073885446374620623698663912062627019361274254243099449147616819214518166010050922456028541511471071805963966687511077787 : Int) * 5706202729524170658810481 * 1224533788043675931622793910343485885792443974189633940777589017560117792719050406616262088715648930755 := rfl
  have hBridge23 : ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH1) = N3.frac (4917073885446374620623698663912062627019361274254243099449147616819214518166010050922456028541511471071805963966687511077787) (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 + (4917073885446374620623698663912062627019361274254243099449147616819214518166010050922456028541511471071805963966687511077787 : Int) * 1) * (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) = (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172 : Int) * 1 * 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH1)) = N3.frac (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172) (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172 : Int) * 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 = (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172 : Int) * 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P05LogY ^ 2) * q11EdgeS000G005082P05LogH1)) = q11EdgeS000G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 0 5 q11EdgeS000G005082P05LogH1 q11EdgeS000G005082P05LogH0 q11EdgeS000G005082P05LogH1_exact hBridge32
theorem q11EdgeS000G005082P05LogP0_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P05LogP0 := by
  have hBridge1 : q11EdgeS000G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P05LogP1_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P05LogP1 := by
  have hBridge1 : q11EdgeS000G005082P05LogP1 = N3.frac (36002287367507710184049) (5706202729524170658810481) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36002287367507710184049 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 1 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP0 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36002287367507710184049 : Int) * 5706202729524170658810481 = (36002287367507710184049 : Int) * 5706202729524170658810481 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP0 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 0 q11EdgeS000G005082P05LogP0 q11EdgeS000G005082P05LogP1 q11EdgeS000G005082P05LogP0_exact hBridge19
theorem q11EdgeS000G005082P05LogP2_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P05LogP2 := by
  have hBridge1 : q11EdgeS000G005082P05LogP2 = N3.frac (1296164695692605248579826884848953069454034401) (32560749590429095528806944031563111682789875451361) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP1 = N3.frac (36002287367507710184049) (5706202729524170658810481) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32560749590429095528806944031563111682789875451361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36002287367507710184049 : Int) * (36002287367507710184049 : Int) * (32560749590429095528806944031563111682789875451361 : Int) = (1296164695692605248579826884848953069454034401 : Int) * 5706202729524170658810481 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP1 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (1296164695692605248579826884848953069454034401) (32560749590429095528806944031563111682789875451361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32560749590429095528806944031563111682789875451361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32560749590429095528806944031563111682789875451361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1296164695692605248579826884848953069454034401 : Int) * 32560749590429095528806944031563111682789875451361 = (1296164695692605248579826884848953069454034401 : Int) * 32560749590429095528806944031563111682789875451361 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP1 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 1 q11EdgeS000G005082P05LogP1 q11EdgeS000G005082P05LogP2 q11EdgeS000G005082P05LogP1_exact hBridge19
theorem q11EdgeS000G005082P05LogP3_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P05LogP3 := by
  have hBridge1 : q11EdgeS000G005082P05LogP3 = N3.frac (46664893849943357272471304835729194099156076594763183452677287469649) (185798238188259526751658200541535847601343959459067003575026163411232514641) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP2 = N3.frac (1296164695692605248579826884848953069454034401) (32560749590429095528806944031563111682789875451361) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (32560749590429095528806944031563111682789875451361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185798238188259526751658200541535847601343959459067003575026163411232514641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1296164695692605248579826884848953069454034401 : Int) * (36002287367507710184049 : Int) * (185798238188259526751658200541535847601343959459067003575026163411232514641 : Int) = (46664893849943357272471304835729194099156076594763183452677287469649 : Int) * 32560749590429095528806944031563111682789875451361 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP2 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (46664893849943357272471304835729194099156076594763183452677287469649) (185798238188259526751658200541535847601343959459067003575026163411232514641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185798238188259526751658200541535847601343959459067003575026163411232514641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185798238188259526751658200541535847601343959459067003575026163411232514641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46664893849943357272471304835729194099156076594763183452677287469649 : Int) * 185798238188259526751658200541535847601343959459067003575026163411232514641 = (46664893849943357272471304835729194099156076594763183452677287469649 : Int) * 185798238188259526751658200541535847601343959459067003575026163411232514641 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP2 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 2 q11EdgeS000G005082P05LogP2 q11EdgeS000G005082P05LogP3 q11EdgeS000G005082P05LogP2_exact hBridge19
theorem q11EdgeS000G005082P05LogP4_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P05LogP4 := by
  have hBridge1 : q11EdgeS000G005082P05LogP4 = N3.frac (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801) (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP3 = N3.frac (46664893849943357272471304835729194099156076594763183452677287469649) (185798238188259526751658200541535847601343959459067003575026163411232514641) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (185798238188259526751658200541535847601343959459067003575026163411232514641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46664893849943357272471304835729194099156076594763183452677287469649 : Int) * (36002287367507710184049 : Int) * (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 : Int) = (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801 : Int) * 185798238188259526751658200541535847601343959459067003575026163411232514641 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP3 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801) (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801 : Int) * 1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 = (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801 : Int) * 1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP3 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 3 q11EdgeS000G005082P05LogP3 q11EdgeS000G005082P05LogP4 q11EdgeS000G005082P05LogP3_exact hBridge19
theorem q11EdgeS000G005082P05LogP5_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P05LogP5 := by
  have hBridge1 : q11EdgeS000G005082P05LogP5 = N3.frac (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249) (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP4 = N3.frac (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801) (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1680042918359903967041443025066410543768357014596131914378530906056699525527200575291428801 : Int) * (36002287367507710184049 : Int) * (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 : Int) = (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249 : Int) * 1060202413890628512227527195102585182504280497133882199807436378839928824864978707027066743476752321 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP4 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249) (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249 : Int) * 6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 = (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249 : Int) * 6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP4 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 4 q11EdgeS000G005082P05LogP4 q11EdgeS000G005082P05LogP5 q11EdgeS000G005082P05LogP4_exact hBridge19
theorem q11EdgeS000G005082P05LogP6_exact : (q11EdgeS000G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P05LogP6 := by
  have hBridge1 : q11EdgeS000G005082P05LogP6 = N3.frac (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201) (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881) := rfl
  have hBridge2 : q11EdgeS000G005082P05LogP5 = N3.frac (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249) (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401) := rfl
  have hBridge3 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hInt4 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge8 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge10 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge9.trans hBridge8
  have hInt11 : (6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60485387936539557851240054511127272924214134938564581337998651208796783749371108931624645443459206965367889395249 : Int) * (36002287367507710184049 : Int) * (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 : Int) = (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201 : Int) * 6049729907990818921759438549516441466149383348155092424206202647795397093782098167125946732415946648335414562121378915876401 * 5706202729524170658810481 := rfl
  have hBridge15 : (q11EdgeS000G005082P05LogP5 * (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201) (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201 : Int) * 34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 = (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201 : Int) * 34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 := rfl
  have hBridge19 : (q11EdgeS000G005082P05LogP5 * (q11EdgeS000G005082P05LogY ^ 2)) = q11EdgeS000G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05LogY ^ 2) 5 q11EdgeS000G005082P05LogP5 q11EdgeS000G005082P05LogP6 q11EdgeS000G005082P05LogP5_exact hBridge19
def q11EdgeS000G005082P05LogPositive : QI := ⟨((937163320803 : Rat) / 1099511627776), ((937163320805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P05LogPositive_exact : logPos q11EdgeS000G005082P05LogArgument q11EdgeS000G005082P05LogK = q11EdgeS000G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P05LogArgument q11EdgeS000G005082P05LogK q11EdgeS000G005082P05LogDown q11EdgeS000G005082P05LogUp q11EdgeS000G005082P05LogY q11EdgeS000G005082P05LogH0 q11EdgeS000G005082P05LogP6 q11EdgeS000G005082P05LogPositive
    q11EdgeS000G005082P05LogDown_exact q11EdgeS000G005082P05LogUp_exact q11EdgeS000G005082P05LogY_exact q11EdgeS000G005082P05LogH0_exact q11EdgeS000G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05LogDown = N3.frac (1289254315033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P05LogUp = N3.frac (644627157517) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G005082P05LogY = N3.frac (189742687257) (2388765942809) := rfl
  have hBridge7 : q11EdgeS000G005082P05LogH0 = N3.frac (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172) (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385) := rfl
  have hBridge8 : q11EdgeS000G005082P05LogP6 = N3.frac (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201) (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289254315033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289254315032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388765942809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388765942808 rfl
  have hInt15 : (0 : Int) * 2388765942809 ≤ (189742687257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189742687257 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189742687257 : Int) * (2334063088461911659498007540227742027094531950313964826418837167018047095624273804394411948008680971080206412380697570123492172 : Int) * (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) = (442871402632136029164492318320060302002272996223216891018887711875113185339933757644946498529435297416758666767356671871441602060483652204 : Int) * 2388765942809 * 2329146014576465284877383841563829964467512589039710583319388019401227881106107794343489491980139459609134606416730882612414385 := rfl
  have hBridge21 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0) = N3.frac (442871402632136029164492318320060302002272996223216891018887711875113185339933757644946498529435297416758666767356671871441602060483652204) (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (442871402632136029164492318320060302002272996223216891018887711875113185339933757644946498529435297416758666767356671871441602060483652204 : Int) * (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) = (885742805264272058328984636640120604004545992446433782037775423750226370679867515289892997058870594833517333534713343742883204120967304408 : Int) * 1 * 5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) = N3.frac (885742805264272058328984636640120604004545992446433782037775423750226370679867515289892997058870594833517333534713343742883204120967304408) (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82462554029961341760545186411454375739895255813613035028885648674946519904387466103748343174866138578321838737624818046327092574114260431013587399044394032236729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189742687257 : Int) * (2177612318026481368765001143059170949967320919156333160697018742376491652732746340689043297438583896203785814073636856413239545096183201 : Int) * (82462554029961341760545186411454375739895255813613035028885648674946519904387466103748343174866138578321838737624818046327092574114260431013587399044394032236729 : Int) = (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 2388765942809 * 34520985313861220749785563890494322257247482603090387498075575455020188562817400364806886668069117700043766999709430110236461004823286063960279358881 := rfl
  have hBridge31 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) = N3.frac (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657) (82462554029961341760545186411454375739895255813613035028885648674946519904387466103748343174866138578321838737624818046327092574114260431013587399044394032236729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388765942809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189742687257 : Int) * (189742687257 : Int) * (5706202729524170658810481 : Int) = (36002287367507710184049 : Int) * 2388765942809 * 2388765942809 := rfl
  have hBridge36 : (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) = N3.frac (36002287367507710184049) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082P05LogY ^ 2) = (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogY) := pow_two q11EdgeS000G005082P05LogY
  have hBridge38 : (q11EdgeS000G005082P05LogY ^ 2) = N3.frac (36002287367507710184049) (5706202729524170658810481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706202729524170658810481 - (36002287367507710184049 : Int) * 1) * (5706202729524170658810481 : Int) = (5670200442156662948626432 : Int) * 1 * 5706202729524170658810481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2)) = N3.frac (5670200442156662948626432) (5706202729524170658810481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82462554029961341760545186411454375739895255813613035028885648674946519904387466103748343174866138578321838737624818046327092574114260431013587399044394032236729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706202729524170658810481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81942270978697780156598710250736100838273952602426773201460460043853176189962495622078563174816736784486424194986122719578077502395034880835025747606619908210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670200442156662948626432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 5706202729524170658810481 * (81942270978697780156598710250736100838273952602426773201460460043853176189962495622078563174816736784486424194986122719578077502395034880835025747606619908210688 : Int) = (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 82462554029961341760545186411454375739895255813613035028885648674946519904387466103748343174866138578321838737624818046327092574114260431013587399044394032236729 * (5670200442156662948626432 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))) = N3.frac (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657) (81942270978697780156598710250736100838273952602426773201460460043853176189962495622078563174816736784486424194986122719578077502395034880835025747606619908210688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81942270978697780156598710250736100838273952602426773201460460043853176189962495622078563174816736784486424194986122719578077502395034880835025747606619908210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * (40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 : Int) = (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 1 * 81942270978697780156598710250736100838273952602426773201460460043853176189962495622078563174816736784486424194986122719578077502395034880835025747606619908210688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2)))) = N3.frac (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657) (40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644627157517 : Int) * 1099511627776 - (1289254315033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289254315033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289254315033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289254315033 : Int) = (1 : Int) * 1099511627776 * (1289254315033 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) / q11EdgeS000G005082P05LogDown) = N3.frac (1) (1289254315033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((885742805264272058328984636640120604004545992446433782037775423750226370679867515289892997058870594833517333534713343742883204120967304408 : Int) * 40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 - (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465) * (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) = (2511169623023120139156288320954636082176305465929792092157672386930418910803317720531655686436941845012079691764401716268511043621322231241886850225757920344138183 : Int) * 5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 * 40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) = N3.frac (2511169623023120139156288320954636082176305465929792092157672386930418910803317720531655686436941845012079691764401716268511043621322231241886850225757920344138183) (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2511169623023120139156288320954636082176305465929792092157672386930418910803317720531655686436941845012079691764401716268511043621322231241886850225757920344138183 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) * (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Int) = (1282195571594626807902096721552777086807387923360051458559705796975000471119240515119374550706831510685223087704968165721281843158090284213345989021441245750769269725453784224023 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogK : Rat) * L2.lo)) = N3.frac (1282195571594626807902096721552777086807387923360051458559705796975000471119240515119374550706831510685223087704968165721281843158090284213345989021441245750769269725453784224023) (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((885742805264272058328984636640120604004545992446433782037775423750226370679867515289892997058870594833517333534713343742883204120967304408 : Int) * 40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 + (413186013026289477797714900214723789805348967533633903201032751367010108613340538324072316272421253382351481259187227215005925759410037091720169657 : Int) * 5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465) * (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) = (2511169623023438292386318563852540322649470803247942210862673285035883706021870318315287958651451380695609456129506126909080617786277785804721595954318544874774073 : Int) * 5563784675449574953052782582254604566024202679408520811503433270933873303062688943123309153500922280536518202725651287955270753312318907465 * 40971135489348890078299355125368050419136976301213386600730230021926588094981247811039281587408368392243212097493061359789038751197517440417512873803309954105344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) = N3.frac (2511169623023438292386318563852540322649470803247942210862673285035883706021870318315287958651451380695609456129506126909080617786277785804721595954318544874774073) (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289254315033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2511169623023438292386318563852540322649470803247942210862673285035883706021870318315287958651451380695609456129506126909080617786277785804721595954318544874774073 : Int) * 1289254315033 + (1 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) * (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) = (2511169623035673184276516015895017090164392765004863157167971291824564730784944516441501972423501514153316415541086073412461287401416687102028062965638673010269753 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 * 1289254315033 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) / q11EdgeS000G005082P05LogDown)) = N3.frac (2511169623035673184276516015895017090164392765004863157167971291824564730784944516441501972423501514153316415541086073412461287401416687102028062965638673010269753) (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2511169623035673184276516015895017090164392765004863157167971291824564730784944516441501972423501514153316415541086073412461287401416687102028062965638673010269753 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440) * (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Int) = (1282195571595823959575986032590201205866782049374602408078068475576276198755855117634431925890235236266247910625561101185660570159054380710277064371162372009685391442564825706217 : Int) * 15773887163399322680145251723266699411367735875967153841281138558441736416567780407250123411152221831013636657534828623518779919211044214560742456414274332330557440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) / q11EdgeS000G005082P05LogDown)) + ((q11EdgeS000G005082P05LogK : Rat) * L2.hi)) = N3.frac (1282195571595823959575986032590201205866782049374602408078068475576276198755855117634431925890235236266247910625561101185660570159054380710277064371162372009685391442564825706217) (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937163320803 : Int) * 1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 ≤ (1282195571594626807902096721552777086807387923360051458559705796975000471119240515119374550706831510685223087704968165721281843158090284213345989021441245750769269725453784224023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763903483779319050902780412931223172743144555354812756996510499023893477544736112995281136659197900653648481186383584662323394900387576841163120428324772000486912414597773262848 rfl
  have hInt114 : (1282195571594626807902096721552777086807387923360051458559705796975000471119240515119374550706831510685223087704968165721281843158090284213345989021441245750769269725453784224023 : Int) * 1099511627776 < ((937163320803 : Int)+1) * 1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740411621983098044295398042733096763185937921830165140769711363620467676684216333680031230889956555581630283303250797921178413190875642473482881045509678943513087585402226737151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogK : Rat) * L2.lo))) = N3.frac (937163320803) 1099511627776 := root129_rdn_cert (937163320803 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937163320805 : Int)-1) * 1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 < (1282195571595823959575986032590201205866782049374602408078068475576276198755855117634431925890235236266247910625561101185660570159054380710277064371162372009685391442564825706217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 575870563669701451309958358344164755405844044791186810446486800312483352617741804258145622885457872101662580221921791455578047482950403776501119551372543686192324644382433083391 rfl
  have hInt118 : (1282195571595823959575986032590201205866782049374602408078068475576276198755855117634431925890235236266247910625561101185660570159054380710277064371162372009685391442564825706217 : Int) * 1099511627776 ≤ (937163320805 : Int) * 1504315105762417095198178455664319935929082477184977897766221862644361154228952446675312367549154456235278764489634382583501808091263219314646001473834450944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928444542092715643888220097320155180523238432393791087319735062331877801611210642417166744663696584133616184267712591127923760608312815538144881922461907257807675355617566916608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) / q11EdgeS000G005082P05LogDown)) + ((q11EdgeS000G005082P05LogK : Rat) * L2.hi))) = N3.frac (937163320805) 1099511627776 := root129_rup_cert (937163320805 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082P05LogPositive.lo = N3.frac (937163320803) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G005082P05LogPositive.hi = N3.frac (937163320805) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937163320803 : Int) * 1099511627776 = (937163320803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogK : Rat) * L2.lo))) = q11EdgeS000G005082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937163320805 : Int) * 1099511627776 = (937163320805 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P05LogY * q11EdgeS000G005082P05LogP6) / ((1 : Rat) - (q11EdgeS000G005082P05LogY ^ 2))))) + ((q11EdgeS000G005082P05LogUp - q11EdgeS000G005082P05LogDown) / q11EdgeS000G005082P05LogDown)) + ((q11EdgeS000G005082P05LogK : Rat) * L2.hi))) = q11EdgeS000G005082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082P05LogValue : QI := ⟨((937163320803 : Rat) / 1099511627776), ((937163320805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G005082P05LogValue_exact : logI q11EdgeS000G005082P05LogArgument = q11EdgeS000G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P05LogArgument q11EdgeS000G005082P05LogK q11EdgeS000G005082P05LogPositive q11EdgeS000G005082P05LogValue q11EdgeS000G005082P05LogK_exact q11EdgeS000G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05LogArgument = N3.frac (3578526922862855750203372225328551254809) (1525933214307723392215291628458506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1525933214307723392215291628458506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1525933214307723392215291628458506249999 rfl
  have hInt7 : (0 : Int) * 1525933214307723392215291628458506250000 < (3578526922862855750203372225328551254809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3578526922862855750203372225328551254808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P05LogPositive.lo = N3.frac (937163320803) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G005082P05LogPositive.hi = N3.frac (937163320805) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G005082P05LogValue.lo = N3.frac (937163320803) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G005082P05LogValue.hi = N3.frac (937163320805) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937163320803 : Int) * 1099511627776 = (937163320803 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G005082P05LogPositive.lo = q11EdgeS000G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937163320805 : Int) * 1099511627776 = (937163320805 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G005082P05LogPositive.hi = q11EdgeS000G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P05AtanMagnitude : Rat := ((59819599845595064197 : Rat) / 377355503125000000)
def q11EdgeS000G005082P05AtanReduced : Rat := ((377355503125000000 : Rat) / 59819599845595064197)
def q11EdgeS000G005082P05AtanRatio : Rat := ((377355503125000000 : Rat) / 59819599845595064197)
def q11EdgeS000G005082P05AtanDown : Rat := ((6935966883 : Rat) / 1099511627776)
def q11EdgeS000G005082P05AtanUp : Rat := ((1733991721 : Rat) / 274877906944)
def q11EdgeS000G005082P05AtanIndex : Nat := 0
theorem q11EdgeS000G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P05AtanArgument = q11EdgeS000G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P05AtanArgument = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt5 : (0 : Int) * 377355503125000000 ≤ (59819599845595064197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59819599845595064197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P05AtanMagnitude = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hInt8 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59819599845595064197 : Int) * 377355503125000000 = (59819599845595064197 : Int) * 377355503125000000 := rfl
  have hBridge11 : q11EdgeS000G005082P05AtanArgument = q11EdgeS000G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P05AtanMagnitude = q11EdgeS000G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P05AtanMagnitude = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt5 : (1 : Int) * 377355503125000000 < (59819599845595064197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59442244342470064196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 377355503125000000 * (59819599845595064197 : Int) = (377355503125000000 : Int) * 1 * (59819599845595064197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P05AtanMagnitude) = N3.frac (377355503125000000) (59819599845595064197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P05AtanReduced = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hInt14 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (377355503125000000 : Int) * 59819599845595064197 = (377355503125000000 : Int) * 59819599845595064197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P05AtanMagnitude) = q11EdgeS000G005082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P05AtanIndex_exact : atIdx q11EdgeS000G005082P05AtanReduced = q11EdgeS000G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P05AtanReduced = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59819599845595064197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59819599845595064196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (377355503125000000 : Int) * 8 < (1 : Int) * 59819599845595064197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56800755820595064196 rfl
  have hBridge13 : q11EdgeS000G005082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P05AtanIndex]
theorem q11EdgeS000G005082P05AtanRatio_exact : (q11EdgeS000G005082P05AtanReduced - (q11EdgeS000G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P05AtanReduced * ((q11EdgeS000G005082P05AtanIndex : Rat) / 4)) = q11EdgeS000G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P05AtanReduced = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((377355503125000000 : Int) * 1 - (0 : Int) * 59819599845595064197) * (59819599845595064197 : Int) = (377355503125000000 : Int) * 59819599845595064197 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P05AtanReduced - ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (377355503125000000) (59819599845595064197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377355503125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59819599845595064197 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P05AtanReduced * ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P05AtanReduced * ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (377355503125000000 : Int) * 1 * (59819599845595064197 : Int) = (377355503125000000 : Int) * 59819599845595064197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P05AtanReduced - ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P05AtanReduced * ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (377355503125000000) (59819599845595064197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P05AtanRatio = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hInt35 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59819599845595064197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (377355503125000000 : Int) * 59819599845595064197 = (377355503125000000 : Int) * 59819599845595064197 := rfl
  have hBridge38 : ((q11EdgeS000G005082P05AtanReduced - ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P05AtanReduced * ((q11EdgeS000G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P05AtanDown_exact : rdn q11EdgeS000G005082P05AtanRatio = q11EdgeS000G005082P05AtanDown := by
  have hBridge1 : q11EdgeS000G005082P05AtanRatio = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hInt2 : 0 < (59819599845595064197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6935966883 : Int) * 59819599845595064197 ≤ (377355503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7840926101349012049 rfl
  have hInt4 : (377355503125000000 : Int) * 1099511627776 < ((6935966883 : Int)+1) * 59819599845595064197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51978673744246052147 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P05AtanRatio) = N3.frac (6935966883) 1099511627776 := root129_rdn_cert (6935966883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6935966883 : Int) * 1099511627776 = (6935966883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P05AtanRatio) = q11EdgeS000G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P05AtanUp_exact : rup q11EdgeS000G005082P05AtanRatio = q11EdgeS000G005082P05AtanUp := by
  have hBridge1 : q11EdgeS000G005082P05AtanRatio = N3.frac (377355503125000000) (59819599845595064197) := rfl
  have hInt2 : 0 < (59819599845595064197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6935966884 : Int)-1) * 59819599845595064197 < (377355503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7840926101349012048 rfl
  have hInt4 : (377355503125000000 : Int) * 1099511627776 ≤ (6935966884 : Int) * 59819599845595064197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51978673744246052148 rfl
  have hBridge5 : (rup q11EdgeS000G005082P05AtanRatio) = N3.frac (6935966884) 1099511627776 := root129_rup_cert (6935966884 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P05AtanUp = N3.frac (1733991721) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6935966884 : Int) * 274877906944 = (1733991721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P05AtanRatio) = q11EdgeS000G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P05AtanH0 : Rat := ((994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G005082P05AtanH1 : Rat := ((822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G005082P05AtanH2 : Rat := ((136043357091186990412626898652928165474400509596862311212846816215701764757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G005082P05AtanH3 : Rat := ((16076020448014935659551534256111380960309831275191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G005082P05AtanH4 : Rat := ((13297751047031502267146735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P05AtanP1 : Rat := ((48107636602072735689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G005082P05AtanP2 : Rat := ((2314344699437088390592821468036454304721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G005082P05AtanP3 : Rat := ((111337653772452697711889545070405572168028063979012897887769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G005082P05AtanP4 : Rat := ((5356191387812547000716921925198154780167971887641039391260574017188691522887841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G005082P05AtanP5 : Rat := ((257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G005082P05AtanP6 : Rat := ((12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G005082P05AtanH6_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 6 0 = q11EdgeS000G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P05AtanH5_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 5 1 = q11EdgeS000G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48107636602072735689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH6)) = q11EdgeS000G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 5 0 q11EdgeS000G005082P05AtanH6 q11EdgeS000G005082P05AtanH5 q11EdgeS000G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e597c1216993da7 : q11EdgeS000G005082P05AtanH4 = N3.frac (13297751047031502267146735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanH4_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 4 2 = q11EdgeS000G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH4 = N3.frac (13297751047031502267146735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e597c1216993da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48107636602072735689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-48107636602072735689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH5) = N3.frac (-48107636602072735689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-48107636602072735689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297751047031502267146735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH5)) = N3.frac (13297751047031502267146735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297751047031502267146735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297751047031502267146735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH5)) = q11EdgeS000G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 4 1 q11EdgeS000G005082P05AtanH5 q11EdgeS000G005082P05AtanH4 q11EdgeS000G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e79e743f0b502866 : q11EdgeS000G005082P05AtanH3 = N3.frac (16076020448014935659551534256111380960309831275191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanH3_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 3 3 = q11EdgeS000G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH3 = N3.frac (16076020448014935659551534256111380960309831275191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e79e743f0b502866
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH4 = N3.frac (13297751047031502267146735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5e597c1216993da7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48107636602072735689 : Int) * (13297751047031502267146735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-71080374999491526999843395390322272203813935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH4) = N3.frac (-71080374999491526999843395390322272203813935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-71080374999491526999843395390322272203813935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076020448014935659551534256111380960309831275191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH4)) = N3.frac (16076020448014935659551534256111380960309831275191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076020448014935659551534256111380960309831275191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076020448014935659551534256111380960309831275191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH4)) = q11EdgeS000G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 3 2 q11EdgeS000G005082P05AtanH4 q11EdgeS000G005082P05AtanH3 q11EdgeS000G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb6ba7dc41686665 : q11EdgeS000G005082P05AtanH2 = N3.frac (136043357091186990412626898652928165474400509596862311212846816215701764757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanH2_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 2 4 = q11EdgeS000G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH2 = N3.frac (136043357091186990412626898652928165474400509596862311212846816215701764757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6ba7dc41686665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH3 = N3.frac (16076020448014935659551534256111380960309831275191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e79e743f0b502866
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-48107636602072735689 : Int) * (16076020448014935659551534256111380960309831275191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-773379349720593057401780855312048863150092512069712503372256765991599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH3) = N3.frac (-773379349720593057401780855312048863150092512069712503372256765991599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-773379349720593057401780855312048863150092512069712503372256765991599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043357091186990412626898652928165474400509596862311212846816215701764757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH3)) = N3.frac (136043357091186990412626898652928165474400509596862311212846816215701764757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043357091186990412626898652928165474400509596862311212846816215701764757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043357091186990412626898652928165474400509596862311212846816215701764757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH3)) = q11EdgeS000G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 2 3 q11EdgeS000G005082P05AtanH3 q11EdgeS000G005082P05AtanH2 q11EdgeS000G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f10ce66a53ea516b : q11EdgeS000G005082P05AtanH1 = N3.frac (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanH1_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 1 5 = q11EdgeS000G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH1 = N3.frac (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f10ce66a53ea516b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH2 = N3.frac (136043357091186990412626898652928165474400509596862311212846816215701764757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6ba7dc41686665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48107636602072735689 : Int) * (136043357091186990412626898652928165474400509596862311212846816215701764757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-6544724385068838718912613394180850319626436551472752120184943400841860184168752276192116312573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH2) = N3.frac (-6544724385068838718912613394180850319626436551472752120184943400841860184168752276192116312573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-6544724385068838718912613394180850319626436551472752120184943400841860184168752276192116312573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH2)) = N3.frac (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH2)) = q11EdgeS000G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 1 4 q11EdgeS000G005082P05AtanH2 q11EdgeS000G005082P05AtanH1 q11EdgeS000G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd9e3fa35e6878be : q11EdgeS000G005082P05AtanH0 = N3.frac (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanH0_exact : hsum (-q11EdgeS000G005082P05AtanDown ^ 2) 0 6 = q11EdgeS000G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge8 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (-48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P05AtanH0 = N3.frac (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9e3fa35e6878be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P05AtanH1 = N3.frac (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f10ce66a53ea516b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-48107636602072735689 : Int) * (822335374656395175205926619035095021571082361797656898173250464181352068844994105502011827121644041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-13186870456333064278059181448847908657266646508249336016819450273679512322299220919333949946512908898119543449378293083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH1) = N3.frac (-13186870456333064278059181448847908657266646508249336016819450273679512322299220919333949946512908898119543449378293083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-13186870456333064278059181448847908657266646508249336016819450273679512322299220919333949946512908898119543449378293083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH1)) = N3.frac (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P05AtanDown ^ 2)) * q11EdgeS000G005082P05AtanH1)) = q11EdgeS000G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P05AtanDown ^ 2) 0 5 q11EdgeS000G005082P05AtanH1 q11EdgeS000G005082P05AtanH0 q11EdgeS000G005082P05AtanH1_exact hBridge33
theorem q11EdgeS000G005082P05AtanP0_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d94a5d9c9020fc8 : q11EdgeS000G005082P05AtanP1 = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP1_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP1 = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d94a5d9c9020fc8
  have hBridge2 : q11EdgeS000G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP0 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48107636602072735689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (48107636602072735689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP0 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 0 q11EdgeS000G005082P05AtanP0 q11EdgeS000G005082P05AtanP1 q11EdgeS000G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_471e042d2c68371e : q11EdgeS000G005082P05AtanP2 = N3.frac (2314344699437088390592821468036454304721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP2_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP2 = N3.frac (2314344699437088390592821468036454304721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_471e042d2c68371e
  have hBridge2 : q11EdgeS000G005082P05AtanP1 = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d94a5d9c9020fc8
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48107636602072735689 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2314344699437088390592821468036454304721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP1 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (2314344699437088390592821468036454304721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2314344699437088390592821468036454304721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2314344699437088390592821468036454304721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP1 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 1 q11EdgeS000G005082P05AtanP1 q11EdgeS000G005082P05AtanP2 q11EdgeS000G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a37b49341c19b9c : q11EdgeS000G005082P05AtanP3 = N3.frac (111337653772452697711889545070405572168028063979012897887769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP3_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP3 = N3.frac (111337653772452697711889545070405572168028063979012897887769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a37b49341c19b9c
  have hBridge2 : q11EdgeS000G005082P05AtanP2 = N3.frac (2314344699437088390592821468036454304721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_471e042d2c68371e
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2314344699437088390592821468036454304721 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (111337653772452697711889545070405572168028063979012897887769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP2 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (111337653772452697711889545070405572168028063979012897887769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111337653772452697711889545070405572168028063979012897887769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (111337653772452697711889545070405572168028063979012897887769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP2 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 2 q11EdgeS000G005082P05AtanP2 q11EdgeS000G005082P05AtanP3 q11EdgeS000G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4afa576efebdc05 : q11EdgeS000G005082P05AtanP4 = N3.frac (5356191387812547000716921925198154780167971887641039391260574017188691522887841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP4_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP4 = N3.frac (5356191387812547000716921925198154780167971887641039391260574017188691522887841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4afa576efebdc05
  have hBridge2 : q11EdgeS000G005082P05AtanP3 = N3.frac (111337653772452697711889545070405572168028063979012897887769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a37b49341c19b9c
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111337653772452697711889545070405572168028063979012897887769 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5356191387812547000716921925198154780167971887641039391260574017188691522887841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP3 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (5356191387812547000716921925198154780167971887641039391260574017188691522887841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5356191387812547000716921925198154780167971887641039391260574017188691522887841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5356191387812547000716921925198154780167971887641039391260574017188691522887841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP3 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 3 q11EdgeS000G005082P05AtanP3 q11EdgeS000G005082P05AtanP4 q11EdgeS000G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb3921028b6ea7ab : q11EdgeS000G005082P05AtanP5 = N3.frac (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP5_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP5 = N3.frac (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb3921028b6ea7ab
  have hBridge2 : q11EdgeS000G005082P05AtanP4 = N3.frac (5356191387812547000716921925198154780167971887641039391260574017188691522887841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4afa576efebdc05
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5356191387812547000716921925198154780167971887641039391260574017188691522887841 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP4 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP4 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 4 q11EdgeS000G005082P05AtanP4 q11EdgeS000G005082P05AtanP5 q11EdgeS000G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49ad8f934741c979 : q11EdgeS000G005082P05AtanP6 = N3.frac (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanP6_exact : (q11EdgeS000G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P05AtanP6 = N3.frac (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49ad8f934741c979
  have hBridge2 : q11EdgeS000G005082P05AtanP5 = N3.frac (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb3921028b6ea7ab
  have hBridge3 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6935966883 : Int) * (6935966883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (48107636602072735689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P05AtanDown ^ 2) = (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanDown) := pow_two q11EdgeS000G005082P05AtanDown
  have hBridge10 : (q11EdgeS000G005082P05AtanDown ^ 2) = N3.frac (48107636602072735689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257673708856037649077543125258381085815458482339451259027311191093636351876641937753281988384857449 : Int) * (48107636602072735689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P05AtanP5 * (q11EdgeS000G005082P05AtanDown ^ 2)) = N3.frac (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P05AtanP5 * (q11EdgeS000G005082P05AtanDown ^ 2)) = q11EdgeS000G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P05AtanDown ^ 2) 5 q11EdgeS000G005082P05AtanP5 q11EdgeS000G005082P05AtanP6 q11EdgeS000G005082P05AtanP5_exact hBridge19
def q11EdgeS000G005082P05AtanSeries : QI := ⟨((108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Rat) / (5005 * 2 ^ 520)), ((108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082P05AtanShifted : QI := ⟨((108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Rat) / (5005 * 2 ^ 520)), ((108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G005082P05AtanPositive : QI := ⟨((512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G005082P05AtanValue : QI := ⟨((1720172951295 : Rat) / 1099511627776), ((1720172951297 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_198a1ffd08e2e4ea : q11EdgeS000G005082P05AtanSeries.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_076ac4a1009dfecb : q11EdgeS000G005082P05AtanSeries.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanSeries_exact : atser q11EdgeS000G005082P05AtanRatio = q11EdgeS000G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P05AtanRatio q11EdgeS000G005082P05AtanDown q11EdgeS000G005082P05AtanUp q11EdgeS000G005082P05AtanH0 q11EdgeS000G005082P05AtanP6 q11EdgeS000G005082P05AtanSeries
    q11EdgeS000G005082P05AtanDown_exact q11EdgeS000G005082P05AtanUp_exact q11EdgeS000G005082P05AtanH0_exact q11EdgeS000G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05AtanDown = N3.frac (6935966883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G005082P05AtanUp = N3.frac (1733991721) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G005082P05AtanH0 = N3.frac (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9e3fa35e6878be
  have hBridge7 : q11EdgeS000G005082P05AtanP6 = N3.frac (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49ad8f934741c979
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6935966883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6935966883 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6935966883 : Int) * (994153016193003473953250822039710723708279463592742803103787032817875654964161560711494127062906552193924601666058406656677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6895412396949234831643700791859960090540589312388268281464456471509619713243359136956517182757313903740772030954747733714458422827791 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) = N3.frac (6895412396949234831643700791859960090540589312388268281464456471509619713243359136956517182757313903740772030954747733714458422827791) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6935966883 : Int) * (12396073147554550430203674489129159944883135153706111476941113093507705520120097377077188224399487153501210901719797361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) = N3.frac (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat)) = N3.frac (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6895412396949234831643700791859960090540589312388268281464456471509619713243359136956517182757313903740772030954747733714458422827791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) - ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat))) = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6895412396949234831643700791859960090540589312388268281464456471509619713243359136956517182757313903740772030954747733714458422827791 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (85978752830683934219846089201511796887319530731318703918769778557727127792869285590142540859192415458868336314727082241366795763 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (108368547086315469863829805182306936628919681987209535751449135563438992382170880629343722551286535615519799585144837706086784233001534461921584793981354152563 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) + ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat))) = N3.frac (108368547086315469863829805182306936628919681987209535751449135563438992382170880629343722551286535615519799585144837706086784233001534461921584793981354152563) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1733991721 : Int) * 1099511627776 - (6935966883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G005082P05AtanUp - q11EdgeS000G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((108368547086315469863829805182306936628919681987209535751449135563438992382170880629343722551286535615519799585144837706086784233001534461921584793981354152563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) + ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P05AtanUp - q11EdgeS000G005082P05AtanDown)) = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P05AtanSeries.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_198a1ffd08e2e4ea
  have hBridge52 : q11EdgeS000G005082P05AtanSeries.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076ac4a1009dfecb
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) - ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat))) = q11EdgeS000G005082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanH0) + ((q11EdgeS000G005082P05AtanDown * q11EdgeS000G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P05AtanUp - q11EdgeS000G005082P05AtanDown)) = q11EdgeS000G005082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_91875486fd8a1907 : q11EdgeS000G005082P05AtanShifted.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93699282dc0889fc : q11EdgeS000G005082P05AtanShifted.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanShifted_exact : atanS q11EdgeS000G005082P05AtanReduced = q11EdgeS000G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P05AtanReduced q11EdgeS000G005082P05AtanRatio q11EdgeS000G005082P05AtanIndex q11EdgeS000G005082P05AtanSeries q11EdgeS000G005082P05AtanShifted
    q11EdgeS000G005082P05AtanIndex_exact q11EdgeS000G005082P05AtanRatio_exact q11EdgeS000G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05AtanSeries.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_198a1ffd08e2e4ea
  have hBridge5 : q11EdgeS000G005082P05AtanSeries.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_076ac4a1009dfecb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P05AtanSeries.lo) = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P05AtanSeries.hi) = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P05AtanShifted.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91875486fd8a1907
  have hBridge17 : q11EdgeS000G005082P05AtanShifted.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93699282dc0889fc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P05AtanSeries.lo) = q11EdgeS000G005082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P05AtanSeries.hi) = q11EdgeS000G005082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_55bc9230f26c8c7b : q11EdgeS000G005082P05AtanPositive.lo = N3.frac (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1bf7f430b2fcc0e : q11EdgeS000G005082P05AtanPositive.hi = N3.frac (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P05AtanPositive_exact : atanP q11EdgeS000G005082P05AtanMagnitude = q11EdgeS000G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P05AtanMagnitude q11EdgeS000G005082P05AtanReduced q11EdgeS000G005082P05AtanShifted q11EdgeS000G005082P05AtanPositive
    q11EdgeS000G005082P05AtanReduced_exact q11EdgeS000G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05AtanMagnitude = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt7 : (1 : Int) * 377355503125000000 < (59819599845595064197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59442244342470064196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P05AtanShifted.lo = N3.frac (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91875486fd8a1907
  have hBridge24 : q11EdgeS000G005082P05AtanShifted.hi = N3.frac (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93699282dc0889fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (108368547101939821358161346300371830764034479347481269455487316173489072965095866182136649479988667661352576900799771496349424380593251580196422661939336483443 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P05AtanShifted.hi) = N3.frac (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (108368547086315469863829805116103296949293052637928047066285051960202953719055478611890993061836647215010449680735081244508624329672915499581731468128921415053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P05AtanShifted.lo) = N3.frac (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P05AtanPositive.lo = N3.frac (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bc9230f26c8c7b
  have hBridge46 : q11EdgeS000G005082P05AtanPositive.hi = N3.frac (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1bf7f430b2fcc0e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P05AtanShifted.hi) = q11EdgeS000G005082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P05AtanShifted.lo) = q11EdgeS000G005082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P05AtanValue_exact : atanI q11EdgeS000G005082P05AtanArgument = q11EdgeS000G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P05AtanArgument q11EdgeS000G005082P05AtanMagnitude q11EdgeS000G005082P05AtanPositive q11EdgeS000G005082P05AtanValue
    q11EdgeS000G005082P05AtanMagnitude_exact q11EdgeS000G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05AtanArgument = N3.frac (59819599845595064197) (377355503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt7 : (0 : Int) * 377355503125000000 ≤ (59819599845595064197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59819599845595064197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P05AtanPositive.lo = N3.frac (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55bc9230f26c8c7b
  have hBridge10 : q11EdgeS000G005082P05AtanPositive.hi = N3.frac (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1bf7f430b2fcc0e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720172951295 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74348609734429141242110022791759237975361901167618852826802830099959077804406250599268566311891145012937279605949025962012166843974726911902532984085313528901416527748661248 rfl
  have hInt13 : (512630211297574534726057907533905313379194596839242525733392517437763765958103422387902972023929326345174075662545204416435793302056420967344124357658020461084580807008843673 : Int) * 1099511627776 < ((1720172951295 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 253317790115974659946210265860683437161523967641291932600474635846463915215701672344546769929931861117866477475219737146010480536268400932735652627611224071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P05AtanPositive.lo) = N3.frac (1720172951295) 1099511627776 := root129_rdn_cert (1720172951295 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720172951297 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74348611535794225965596808083182306383872763049737861561826899537799524795236283442720433176684877436262474637892970555528132392396797460703260782910038207319828135344603135 rfl
  have hInt17 : (512630211297872545582309191597371438636180308136431459201644433815905726639657999482997743704769154679954304367452452729786360550347555616941372054890397886737939886922795111 : Int) * 1099511627776 ≤ (1720172951297 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253317788314609575222723480569260368753013105759172923865450566408623468224871639501094903065138128694541282443275792552494514987846330383934924828786499392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G005082P05AtanPositive.hi) = N3.frac (1720172951297) 1099511627776 := root129_rup_cert (1720172951297 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P05AtanValue.lo = N3.frac (1720172951295) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082P05AtanValue.hi = N3.frac (1720172951297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720172951295 : Int) * 1099511627776 = (1720172951295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P05AtanPositive.lo) = q11EdgeS000G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720172951297 : Int) * 1099511627776 = (1720172951297 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P05AtanPositive.hi) = q11EdgeS000G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P05 : EV := ⟨⟨((-949560355199 : Rat) / 1099511627776), ((-949560355197 : Rat) / 1099511627776)⟩, ⟨((937163320803 : Rat) / 2199023255552), ((937163320805 : Rat) / 2199023255552)⟩, ⟨((1720172951295 : Rat) / 1099511627776), ((1720172951297 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082P05AtU_exact : edge q11EdgeS000G005082P05U q11EdgeS000G005082Y = q11EdgeS000G005082P05 := by
  refine q11Edge082_exact q11EdgeS000G005082P05U q11EdgeS000G005082Y q11EdgeS000G005082P05LogArgument q11EdgeS000G005082P05AtanArgument q11EdgeS000G005082P05LogValue q11EdgeS000G005082P05AtanValue q11EdgeS000G005082P05
    q11EdgeS000G005082P05LogArgument_exact q11EdgeS000G005082P05AtanArgument_exact q11EdgeS000G005082P05LogValue_exact q11EdgeS000G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P05U = N3.frac (59819599845595064197) (39063195136953702500) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (39063195136953702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39063195136953702499 rfl
  have hInt18 : (0 : Int) * 39063195136953702500 ≤ (59819599845595064197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59819599845595064197 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P05LogValue.lo = N3.frac (937163320803) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G005082P05LogValue.hi = N3.frac (937163320805) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937163320803 : Int) * (2199023255552 : Int) = (937163320803 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) = N3.frac (937163320803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937163320805 : Int) * (2199023255552 : Int) = (937163320805 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) = N3.frac (937163320805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P05AtanValue.lo = N3.frac (1720172951295) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082P05AtanValue.hi = N3.frac (1720172951297) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937163320803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261859934749 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261859934749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59819599845595064197 : Int) * (-1261859934749 : Int) * (85900874542326985371450081280000 : Int) = (-75483956357873878182702886081553 : Int) * 39063195136953702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75483956357873878182702886081553) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1720172951295 : Int) * (1073760931779087317143126016 : Int) = (16227918237448521132421875 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.lo) = N3.frac (16227918237448521132421875) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75483956357873878182702886081553 : Int) * 1073760931779087317143126016 + (16227918237448521132421875 : Int) * 85900874542326985371450081280000) * (85900874542326985371450081280000 : Int) = (-74185722898877996492109136081553 : Int) * 85900874542326985371450081280000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.lo)) = N3.frac (-74185722898877996492109136081553) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937163320805 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261859934747 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261859934747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2962099122149206392118968320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59819599845595064197 : Int) * (-1261859934747 : Int) * (2962099122149206392118968320000 : Int) = (-2602895046819111689069368825971 : Int) * 39063195136953702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2602895046819111689069368825971) (2962099122149206392118968320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1720172951297 : Int) * (1073760931779087317143126016 : Int) = (16227918237467388907578125 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.hi) = N3.frac (16227918237467388907578125) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2962099122149206392118968320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85900874542326985371450081280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2602895046819111689069368825971 : Int) * 1073760931779087317143126016 + (16227918237467388907578125 : Int) * 2962099122149206392118968320000) * (85900874542326985371450081280000 : Int) = (-74185722898756847870405445953159 : Int) * 2962099122149206392118968320000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.hi)) = N3.frac (-74185722898756847870405445953159) (85900874542326985371450081280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-949560355199 : Int) * 85900874542326985371450081280000 ≤ (-74185722898877996492109136081553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32125422248481981464787258703872 rfl
  have hInt80 : (-74185722898877996492109136081553 : Int) * 1099511627776 < ((-949560355199 : Int)+1) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53775452293845003906662822576127 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.lo))) = N3.frac (-949560355199) 1099511627776 := root129_rdn_cert (-949560355199 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85900874542326985371450081280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-949560355197 : Int)-1) * 85900874542326985371450081280000 < (-74185722898756847870405445953159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79428865958398171509726554095615 rfl
  have hInt84 : (-74185722898756847870405445953159 : Int) * 1099511627776 ≤ (-949560355197 : Int) * 85900874542326985371450081280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6472008583928813861723527184384 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.hi))) = N3.frac (-949560355197) 1099511627776 := root129_rup_cert (-949560355197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P05.g.lo = N3.frac (-949560355199) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-949560355199 : Int) * 1099511627776 = (-949560355199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.lo))) = q11EdgeS000G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P05.g.hi = N3.frac (-949560355197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-949560355197 : Int) * 1099511627776 = (-949560355197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P05AtanValue.hi))) = q11EdgeS000G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P05.l.lo = N3.frac (937163320803) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937163320803 : Int) * 2199023255552 = (937163320803 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.lo) = q11EdgeS000G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P05.l.hi = N3.frac (937163320805) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937163320805 : Int) * 2199023255552 = (937163320805 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P05LogValue.hi) = q11EdgeS000G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P05.a.lo = N3.frac (1720172951295) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720172951295 : Int) * 1099511627776 = (1720172951295 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082P05AtanValue.lo = q11EdgeS000G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P05.a.hi = N3.frac (1720172951297) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720172951297 : Int) * 1099511627776 = (1720172951297 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082P05AtanValue.hi = q11EdgeS000G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P05_exact : edge (q11EdgeS000G005082X - pinnedEdge 5) q11EdgeS000G005082Y = q11EdgeS000G005082P05 := by
  rw [q11EdgeS000G005082P05U_exact]
  exact q11EdgeS000G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
