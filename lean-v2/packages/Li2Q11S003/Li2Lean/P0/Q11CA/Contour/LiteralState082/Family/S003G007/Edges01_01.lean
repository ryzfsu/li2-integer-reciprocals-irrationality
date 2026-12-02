/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G007.Coordinates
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
def q11EdgeS003G007082P01U : Rat := ((5065863117309453780583 : Rat) / 2524061086615663022500)
def q11EdgeS003G007082P01LogArgument : Rat := ((25978415984119252816769647556739111507819889 : Rat) / 6370884368967441550741825827273835506250000)
def q11EdgeS003G007082P01AtanArgument : Rat := ((5065863117309453780583 : Rat) / 561646562175000000000)
theorem q11EdgeS003G007082P01U_exact : q11EdgeS003G007082X - pinnedEdge 1 = q11EdgeS003G007082P01U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (12 : Int) * 5048122173231326045000) * (2524061086615663022500 : Int) = (5065863117309453780583 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 1) = N3.frac (5065863117309453780583) (2524061086615663022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P01U = N3.frac (5065863117309453780583) (2524061086615663022500) := rfl
  have hInt9 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5065863117309453780583 : Int) * 2524061086615663022500 = (5065863117309453780583 : Int) * 2524061086615663022500 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 1) = q11EdgeS003G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P01LogArgument_exact : q11EdgeS003G007082P01U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P01LogArgument := by
  have hBridge1 : q11EdgeS003G007082P01U = N3.frac (5065863117309453780583) (2524061086615663022500) := rfl
  have hInt2 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5065863117309453780583 : Int) * (5065863117309453780583 : Int) * (6370884368967441550741825827273835506250000 : Int) = (25662969123316256676039022556739111507819889 : Int) * 2524061086615663022500 * 2524061086615663022500 := rfl
  have hBridge6 : (q11EdgeS003G007082P01U * q11EdgeS003G007082P01U) = N3.frac (25662969123316256676039022556739111507819889) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01U ^ 2) = (q11EdgeS003G007082P01U * q11EdgeS003G007082P01U) := pow_two q11EdgeS003G007082P01U
  have hBridge8 : (q11EdgeS003G007082P01U ^ 2) = N3.frac (25662969123316256676039022556739111507819889) (6370884368967441550741825827273835506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224658624870000000 : Int) * (224658624870000000 : Int) * (1019341499034790648118692132363813681 : Int) = (50471497728479382516900000000000000 : Int) * 1009624434646265209 * 1009624434646265209 := rfl
  have hBridge14 : (q11EdgeS003G007082Y * q11EdgeS003G007082Y) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G007082Y ^ 2) = (q11EdgeS003G007082Y * q11EdgeS003G007082Y) := pow_two q11EdgeS003G007082Y
  have hBridge16 : (q11EdgeS003G007082Y ^ 2) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := hBridge15.trans hBridge14
  have hInt17 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25662969123316256676039022556739111507819889 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 6370884368967441550741825827273835506250000) * (6370884368967441550741825827273835506250000 : Int) = (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P01U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P01LogArgument = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := rfl
  have hInt23 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 = (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P01U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P01AtanArgument_exact : q11EdgeS003G007082P01U / q11EdgeS003G007082Y = q11EdgeS003G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P01U = N3.frac (5065863117309453780583) (2524061086615663022500) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5065863117309453780583 : Int) * 1009624434646265209 * (561646562175000000000 : Int) = (5065863117309453780583 : Int) * 2524061086615663022500 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P01U / q11EdgeS003G007082Y) = N3.frac (5065863117309453780583) (561646562175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P01AtanArgument = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hInt10 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5065863117309453780583 : Int) * 561646562175000000000 = (5065863117309453780583 : Int) * 561646562175000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P01U / q11EdgeS003G007082Y) = q11EdgeS003G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P01LogK : Int := 2
def q11EdgeS003G007082P01LogDown : Rat := ((280215908729 : Rat) / 274877906944)
def q11EdgeS003G007082P01LogUp : Rat := ((1120863634917 : Rat) / 1099511627776)
def q11EdgeS003G007082P01LogY : Rat := ((5338001785 : Rat) / 555093815673)
theorem q11EdgeS003G007082P01LogK_exact : logRed q11EdgeS003G007082P01LogArgument = q11EdgeS003G007082P01LogK := by
  have hBridge1 : q11EdgeS003G007082P01LogArgument = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := rfl
  have hInt2 : (6370884368967441550741825827273835506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-479585125110640112796933409607686189410991 : Int) * 25978415984119252816769647556739111507819889 + (1955593785473044088275087378801418453790308 : Int) * 6370884368967441550741825827273835506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P01LogArgument.num = (25978415984119252816769647556739111507819889 : Int) ∧ q11EdgeS003G007082P01LogArgument.den = (6370884368967441550741825827273835506250000 : Nat) := N3.canonical hInt2 (-479585125110640112796933409607686189410991) (1955593785473044088275087378801418453790308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25978415984119252816769647556739111507819889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25978415984119252816769647556739111507819889 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25978415984119252816769647556739111507819889 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6370884368967441550741825827273835506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6370884368967441550741825827273835506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6370884368967441550741825827273835506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25978415984119252816769647556739111507819889 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P01LogArgument / pow2z (2 : Int)) = N3.frac (25978415984119252816769647556739111507819889) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25978415984119252816769647556739111507819889 : Int) * 3 ≤ (4 : Int) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23998901951121306361560270566164033576540333 rfl
  have hBridge42 : (q11EdgeS003G007082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25483537475869766202967303309095342025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25483537475869766202967303309095342024999999 rfl
  have hInt45 : (2 : Int) * 25483537475869766202967303309095342025000000 ≤ (25978415984119252816769647556739111507819889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26968173000618226044374336052026650473459667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25978415984119252816769647556739111507819889 : Int) - (Nat.log2 6370884368967441550741825827273835506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G007082P01LogDown_exact : rdn (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK) = q11EdgeS003G007082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogArgument = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := rfl
  have hInt10 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25978415984119252816769647556739111507819889 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK) = N3.frac (25978415984119252816769647556739111507819889) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25483537475869766202967303309095342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1120863634916 : Int) * 25483537475869766202967303309095342025000000 ≤ (25978415984119252816769647556739111507819889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19522845382249243009161666781267762517636864 rfl
  have hInt18 : (25978415984119252816769647556739111507819889 : Int) * 1099511627776 < ((1120863634916 : Int)+1) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5960692093620523193805636527827579507363135 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK)) = N3.frac (1120863634916) 1099511627776 := root129_rdn_cert (1120863634916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P01LogDown = N3.frac (280215908729) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1120863634916 : Int) * 274877906944 = (280215908729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK)) = q11EdgeS003G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P01LogUp_exact : rup (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK) = q11EdgeS003G007082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogArgument = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := rfl
  have hInt10 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25483537475869766202967303309095342025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25978415984119252816769647556739111507819889 : Int) * 1 * (25483537475869766202967303309095342025000000 : Int) = (25978415984119252816769647556739111507819889 : Int) * 6370884368967441550741825827273835506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK) = N3.frac (25978415984119252816769647556739111507819889) (25483537475869766202967303309095342025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25483537475869766202967303309095342025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1120863634917 : Int)-1) * 25483537475869766202967303309095342025000000 < (25978415984119252816769647556739111507819889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19522845382249243009161666781267762517636863 rfl
  have hInt18 : (25978415984119252816769647556739111507819889 : Int) * 1099511627776 ≤ (1120863634917 : Int) * 25483537475869766202967303309095342025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5960692093620523193805636527827579507363136 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK)) = N3.frac (1120863634917) 1099511627776 := root129_rup_cert (1120863634917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P01LogUp = N3.frac (1120863634917) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1120863634917 : Int) * 1099511627776 = (1120863634917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P01LogArgument / pow2z q11EdgeS003G007082P01LogK)) = q11EdgeS003G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P01LogY_exact : logCoordinate q11EdgeS003G007082P01LogDown = q11EdgeS003G007082P01LogY := by
  have hBridge1 : q11EdgeS003G007082P01LogDown = N3.frac (280215908729) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((280215908729 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (5338001785 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P01LogDown - (1 : Rat)) = N3.frac (5338001785) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((280215908729 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (555093815673 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P01LogDown + (1 : Rat)) = N3.frac (555093815673) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5338001785 : Int) * 274877906944 * (555093815673 : Int) = (5338001785 : Int) * 274877906944 * (555093815673 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P01LogDown - (1 : Rat)) / (q11EdgeS003G007082P01LogDown + (1 : Rat))) = N3.frac (5338001785) (555093815673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P01LogDown = ((q11EdgeS003G007082P01LogDown - (1 : Rat)) / (q11EdgeS003G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P01LogDown = N3.frac (5338001785) (555093815673) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt23 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5338001785 : Int) * 555093815673 = (5338001785 : Int) * 555093815673 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P01LogDown = q11EdgeS003G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P01LogH0 : Rat := ((23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972 : Rat) / 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997)
def q11EdgeS003G007082P01LogH1 : Rat := ((25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871 : Rat) / 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493)
def q11EdgeS003G007082P01LogH2 : Rat := ((250308291979824239226148850977138494980223769492536382671392018745188192 : Rat) / 1251458790571172832583662207495136984928308907585261748964945455824496585)
def q11EdgeS003G007082P01LogH3 : Rat := ((116050487473873302146743815785758761374598518239 : Rat) / 812294983538028172777033703636727302855481069573)
def q11EdgeS003G007082P01LogH4 : Rat := ((41847864624074388562324 : Rat) / 376602287353612833874691)
def q11EdgeS003G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P01LogP1 : Rat := ((28494263056663186225 : Rat) / 308129144198410500442929)
def q11EdgeS003G007082P01LogP2 : Rat := ((811923027142320464636971023169029750625 : Rat) / 94943569504444851363549393931565528905186099041)
def q11EdgeS003G007082P01LogP3 : Rat := ((23135148317155563436979085923910643274888686787229685140625 : Rat) / 29254880818546897385072623032353851595726701735759365560219504162131089)
def q11EdgeS003G007082P01LogP4 : Rat := ((659219002003949253924447053139854855110684497184509215374653335346349687890625 : Rat) / 9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681)
def q11EdgeS003G007082P01LogP5 : Rat := ((18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625 : Rat) / 2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649)
def q11EdgeS003G007082P01LogP6 : Rat := ((535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625 : Rat) / 855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921)
theorem q11EdgeS003G007082P01LogH6_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 6 0 = q11EdgeS003G007082P01LogH6 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P01LogH5_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 5 1 = q11EdgeS003G007082P01LogH5 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 308129144198410500442929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH6)) = q11EdgeS003G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 5 0 q11EdgeS003G007082P01LogH6 q11EdgeS003G007082P01LogH5 q11EdgeS003G007082P01LogH6_exact hBridge32
theorem q11EdgeS003G007082P01LogH4_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 4 2 = q11EdgeS003G007082P01LogH4 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH4 = N3.frac (41847864624074388562324) (376602287353612833874691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3389420586182515504872219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (1 : Int) * (3389420586182515504872219 : Int) = (28494263056663186225 : Int) * 308129144198410500442929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH5) = N3.frac (28494263056663186225) (3389420586182515504872219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3389420586182515504872219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376602287353612833874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3389420586182515504872219 + (28494263056663186225 : Int) * 9) * (376602287353612833874691 : Int) = (41847864624074388562324 : Int) * 9 * 3389420586182515504872219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH5)) = N3.frac (41847864624074388562324) (376602287353612833874691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376602287353612833874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376602287353612833874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41847864624074388562324 : Int) * 376602287353612833874691 = (41847864624074388562324 : Int) * 376602287353612833874691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH5)) = q11EdgeS003G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 4 1 q11EdgeS003G007082P01LogH5 q11EdgeS003G007082P01LogH4 q11EdgeS003G007082P01LogH5_exact hBridge32
theorem q11EdgeS003G007082P01LogH3_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 3 3 = q11EdgeS003G007082P01LogH3 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH3 = N3.frac (116050487473873302146743815785758761374598518239) (812294983538028172777033703636727302855481069573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH4 = N3.frac (41847864624074388562324) (376602287353612833874691) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (376602287353612833874691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116042140505432596111004814805246757550783009939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (41847864624074388562324 : Int) * (116042140505432596111004814805246757550783009939 : Int) = (1192424062958005105571568644571974830786900 : Int) * 308129144198410500442929 * 376602287353612833874691 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH4) = N3.frac (1192424062958005105571568644571974830786900) (116042140505432596111004814805246757550783009939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116042140505432596111004814805246757550783009939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (812294983538028172777033703636727302855481069573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116042140505432596111004814805246757550783009939 + (1192424062958005105571568644571974830786900 : Int) * 7) * (812294983538028172777033703636727302855481069573 : Int) = (116050487473873302146743815785758761374598518239 : Int) * 7 * 116042140505432596111004814805246757550783009939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH4)) = N3.frac (116050487473873302146743815785758761374598518239) (812294983538028172777033703636727302855481069573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (812294983538028172777033703636727302855481069573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (812294983538028172777033703636727302855481069573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116050487473873302146743815785758761374598518239 : Int) * 812294983538028172777033703636727302855481069573 = (116050487473873302146743815785758761374598518239 : Int) * 812294983538028172777033703636727302855481069573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH4)) = q11EdgeS003G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 3 2 q11EdgeS003G007082P01LogH4 q11EdgeS003G007082P01LogH3 q11EdgeS003G007082P01LogH4_exact hBridge32
theorem q11EdgeS003G007082P01LogH2_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 2 4 = q11EdgeS003G007082P01LogH2 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH2 = N3.frac (250308291979824239226148850977138494980223769492536382671392018745188192) (1251458790571172832583662207495136984928308907585261748964945455824496585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH3 = N3.frac (116050487473873302146743815785758761374598518239) (812294983538028172777033703636727302855481069573) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (812294983538028172777033703636727302855481069573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250291758114234566516732441499027396985661781517052349792989091164899317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (116050487473873302146743815785758761374598518239 : Int) * (250291758114234566516732441499027396985661781517052349792989091164899317 : Int) = (3306773117934541883281895622219598912397595096806575680585516057775 : Int) * 308129144198410500442929 * 812294983538028172777033703636727302855481069573 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH3) = N3.frac (3306773117934541883281895622219598912397595096806575680585516057775) (250291758114234566516732441499027396985661781517052349792989091164899317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250291758114234566516732441499027396985661781517052349792989091164899317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1251458790571172832583662207495136984928308907585261748964945455824496585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250291758114234566516732441499027396985661781517052349792989091164899317 + (3306773117934541883281895622219598912397595096806575680585516057775 : Int) * 5) * (1251458790571172832583662207495136984928308907585261748964945455824496585 : Int) = (250308291979824239226148850977138494980223769492536382671392018745188192 : Int) * 5 * 250291758114234566516732441499027396985661781517052349792989091164899317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH3)) = N3.frac (250308291979824239226148850977138494980223769492536382671392018745188192) (1251458790571172832583662207495136984928308907585261748964945455824496585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1251458790571172832583662207495136984928308907585261748964945455824496585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1251458790571172832583662207495136984928308907585261748964945455824496585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250308291979824239226148850977138494980223769492536382671392018745188192 : Int) * 1251458790571172832583662207495136984928308907585261748964945455824496585 = (250308291979824239226148850977138494980223769492536382671392018745188192 : Int) * 1251458790571172832583662207495136984928308907585261748964945455824496585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH3)) = q11EdgeS003G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 2 3 q11EdgeS003G007082P01LogH3 q11EdgeS003G007082P01LogH2 q11EdgeS003G007082P01LogH3_exact hBridge32
theorem q11EdgeS003G007082P01LogH1_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 1 5 = q11EdgeS003G007082P01LogH1 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH1 = N3.frac (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871) (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH2 = N3.frac (250308291979824239226148850977138494980223769492536382671392018745188192) (1251458790571172832583662207495136984928308907585261748964945455824496585) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1251458790571172832583662207495136984928308907585261748964945455824496585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (250308291979824239226148850977138494980223769492536382671392018745188192 : Int) * (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) = (1426470063387433585679851329386122699175609529090471073566869911424654253095957069193411040 : Int) * 308129144198410500442929 * 1251458790571172832583662207495136984928308907585261748964945455824496585 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH2) = N3.frac (1426470063387433585679851329386122699175609529090471073566869911424654253095957069193411040) (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 + (1426470063387433585679851329386122699175609529090471073566869911424654253095957069193411040 : Int) * 3) * (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) = (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871 : Int) * 3 * 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH2)) = N3.frac (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871) (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871 : Int) * 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 = (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871 : Int) * 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH2)) = q11EdgeS003G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 1 4 q11EdgeS003G007082P01LogH2 q11EdgeS003G007082P01LogH1 q11EdgeS003G007082P01LogH2_exact hBridge32
theorem q11EdgeS003G007082P01LogH0_exact : hsum (q11EdgeS003G007082P01LogY ^ 2) 0 6 = q11EdgeS003G007082P01LogH0 := by
  have hBridge1 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt2 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge6 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge8 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P01LogH0 = N3.frac (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972) (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P01LogH1 = N3.frac (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871) (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493) := rfl
  have hInt19 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28494263056663186225 : Int) * (25708821545948275493651561339920497143523410257099328726424769648627001890062018989137923270871 : Int) * (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) = (732553924007060489195921947694709270164230454860733437899296828030294181809803879047501287735026911580124590951975 : Int) * 308129144198410500442929 * 77122185227654664180197644465773333062472703942710714766053608336146731707426769096206189579493 := rfl
  have hBridge23 : ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH1) = N3.frac (732553924007060489195921947694709270164230454860733437899296828030294181809803879047501287735026911580124590951975) (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 + (732553924007060489195921947694709270164230454860733437899296828030294181809803879047501287735026911580124590951975 : Int) * 1) * (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) = (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972 : Int) * 1 * 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH1)) = N3.frac (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972) (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972 : Int) * 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 = (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972 : Int) * 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P01LogY ^ 2) * q11EdgeS003G007082P01LogH1)) = q11EdgeS003G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 0 5 q11EdgeS003G007082P01LogH1 q11EdgeS003G007082P01LogH0 q11EdgeS003G007082P01LogH1_exact hBridge32
theorem q11EdgeS003G007082P01LogP0_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P01LogP0 := by
  have hBridge1 : q11EdgeS003G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P01LogP1_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P01LogP1 := by
  have hBridge1 : q11EdgeS003G007082P01LogP1 = N3.frac (28494263056663186225) (308129144198410500442929) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28494263056663186225 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 1 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP0 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28494263056663186225 : Int) * 308129144198410500442929 = (28494263056663186225 : Int) * 308129144198410500442929 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP0 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 0 q11EdgeS003G007082P01LogP0 q11EdgeS003G007082P01LogP1 q11EdgeS003G007082P01LogP0_exact hBridge19
theorem q11EdgeS003G007082P01LogP2_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P01LogP2 := by
  have hBridge1 : q11EdgeS003G007082P01LogP2 = N3.frac (811923027142320464636971023169029750625) (94943569504444851363549393931565528905186099041) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP1 = N3.frac (28494263056663186225) (308129144198410500442929) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94943569504444851363549393931565528905186099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28494263056663186225 : Int) * (28494263056663186225 : Int) * (94943569504444851363549393931565528905186099041 : Int) = (811923027142320464636971023169029750625 : Int) * 308129144198410500442929 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP1 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (811923027142320464636971023169029750625) (94943569504444851363549393931565528905186099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94943569504444851363549393931565528905186099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94943569504444851363549393931565528905186099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811923027142320464636971023169029750625 : Int) * 94943569504444851363549393931565528905186099041 = (811923027142320464636971023169029750625 : Int) * 94943569504444851363549393931565528905186099041 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP1 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 1 q11EdgeS003G007082P01LogP1 q11EdgeS003G007082P01LogP2 q11EdgeS003G007082P01LogP1_exact hBridge19
theorem q11EdgeS003G007082P01LogP3_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P01LogP3 := by
  have hBridge1 : q11EdgeS003G007082P01LogP3 = N3.frac (23135148317155563436979085923910643274888686787229685140625) (29254880818546897385072623032353851595726701735759365560219504162131089) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP2 = N3.frac (811923027142320464636971023169029750625) (94943569504444851363549393931565528905186099041) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (94943569504444851363549393931565528905186099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29254880818546897385072623032353851595726701735759365560219504162131089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811923027142320464636971023169029750625 : Int) * (28494263056663186225 : Int) * (29254880818546897385072623032353851595726701735759365560219504162131089 : Int) = (23135148317155563436979085923910643274888686787229685140625 : Int) * 94943569504444851363549393931565528905186099041 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP2 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (23135148317155563436979085923910643274888686787229685140625) (29254880818546897385072623032353851595726701735759365560219504162131089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29254880818546897385072623032353851595726701735759365560219504162131089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29254880818546897385072623032353851595726701735759365560219504162131089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23135148317155563436979085923910643274888686787229685140625 : Int) * 29254880818546897385072623032353851595726701735759365560219504162131089 = (23135148317155563436979085923910643274888686787229685140625 : Int) * 29254880818546897385072623032353851595726701735759365560219504162131089 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP2 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 2 q11EdgeS003G007082P01LogP2 q11EdgeS003G007082P01LogP3 q11EdgeS003G007082P01LogP2_exact hBridge19
theorem q11EdgeS003G007082P01LogP4_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P01LogP4 := by
  have hBridge1 : q11EdgeS003G007082P01LogP4 = N3.frac (659219002003949253924447053139854855110684497184509215374653335346349687890625) (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP3 = N3.frac (23135148317155563436979085923910643274888686787229685140625) (29254880818546897385072623032353851595726701735759365560219504162131089) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (29254880818546897385072623032353851595726701735759365560219504162131089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23135148317155563436979085923910643274888686787229685140625 : Int) * (28494263056663186225 : Int) * (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 : Int) = (659219002003949253924447053139854855110684497184509215374653335346349687890625 : Int) * 29254880818546897385072623032353851595726701735759365560219504162131089 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP3 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (659219002003949253924447053139854855110684497184509215374653335346349687890625) (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (659219002003949253924447053139854855110684497184509215374653335346349687890625 : Int) * 9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 = (659219002003949253924447053139854855110684497184509215374653335346349687890625 : Int) * 9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP3 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 3 q11EdgeS003G007082P01LogP3 q11EdgeS003G007082P01LogP4 q11EdgeS003G007082P01LogP3_exact hBridge19
theorem q11EdgeS003G007082P01LogP5_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P01LogP5 := by
  have hBridge1 : q11EdgeS003G007082P01LogP5 = N3.frac (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625) (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP4 = N3.frac (659219002003949253924447053139854855110684497184509215374653335346349687890625) (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (659219002003949253924447053139854855110684497184509215374653335346349687890625 : Int) * (28494263056663186225 : Int) * (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 : Int) = (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625 : Int) * 9014281390245350358724400002492986981327978382914239388240032143185981628140791193063061119681 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP4 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625) (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625 : Int) * 2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 = (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625 : Int) * 2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP4 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 4 q11EdgeS003G007082P01LogP4 q11EdgeS003G007082P01LogP5 q11EdgeS003G007082P01LogP4_exact hBridge19
theorem q11EdgeS003G007082P01LogP6_exact : (q11EdgeS003G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P01LogP6 := by
  have hBridge1 : q11EdgeS003G007082P01LogP6 = N3.frac (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625) (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921) := rfl
  have hBridge2 : q11EdgeS003G007082P01LogP5 = N3.frac (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625) (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649) := rfl
  have hBridge3 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hInt4 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge8 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge10 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge9.trans hBridge8
  have hInt11 : (2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18783959655051506153585401222312755475566804797405273759995349527188699182270971223292111806640625 : Int) * (28494263056663186225 : Int) * (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 : Int) = (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625 : Int) * 2777562810339957837785804033931432300293808524540859893705310602118601987418119706780711868408999073702695649179185649 * 308129144198410500442929 := rfl
  have hBridge15 : (q11EdgeS003G007082P01LogP5 * (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625) (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625 : Int) * 855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 = (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625 : Int) * 855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 := rfl
  have hBridge19 : (q11EdgeS003G007082P01LogP5 * (q11EdgeS003G007082P01LogY ^ 2)) = q11EdgeS003G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01LogY ^ 2) 5 q11EdgeS003G007082P01LogP5 q11EdgeS003G007082P01LogP6 q11EdgeS003G007082P01LogP5_exact hBridge19
def q11EdgeS003G007082P01LogPositive : QI := ⟨((386348524811 : Rat) / 274877906944), ((772697049623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P01LogPositive_exact : logPos q11EdgeS003G007082P01LogArgument q11EdgeS003G007082P01LogK = q11EdgeS003G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P01LogArgument q11EdgeS003G007082P01LogK q11EdgeS003G007082P01LogDown q11EdgeS003G007082P01LogUp q11EdgeS003G007082P01LogY q11EdgeS003G007082P01LogH0 q11EdgeS003G007082P01LogP6 q11EdgeS003G007082P01LogPositive
    q11EdgeS003G007082P01LogDown_exact q11EdgeS003G007082P01LogUp_exact q11EdgeS003G007082P01LogY_exact q11EdgeS003G007082P01LogH0_exact q11EdgeS003G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01LogDown = N3.frac (280215908729) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082P01LogUp = N3.frac (1120863634917) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P01LogY = N3.frac (5338001785) (555093815673) := rfl
  have hBridge7 : q11EdgeS003G007082P01LogH0 = N3.frac (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972) (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997) := rfl
  have hBridge8 : q11EdgeS003G007082P01LogP6 = N3.frac (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625) (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (280215908729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280215908728 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (555093815673 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555093815672 rfl
  have hInt15 : (0 : Int) * 555093815673 ≤ (5338001785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5338001785 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5338001785 : Int) * (23764325486832535228212185990027726611783859384859995379583334448287180630981278406336249042120282657479087345346206972 : Int) * (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) = (126854011868033067044272031173519996853194243430571657311307591841208960400795490434604852697042609010327911849628964259515445020 : Int) * 555093815673 * 23763592932908528167722990068080031902513695154405134646145435151459150336799468602457201540832547630567507220755254997 := rfl
  have hBridge21 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0) = N3.frac (126854011868033067044272031173519996853194243430571657311307591841208960400795490434604852697042609010327911849628964259515445020) (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (126854011868033067044272031173519996853194243430571657311307591841208960400795490434604852697042609010327911849628964259515445020 : Int) * (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) = (253708023736066134088544062347039993706388486861143314622615183682417920801590980869209705394085218020655823699257928519030890040 : Int) * 1 * 13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) = N3.frac (253708023736066134088544062347039993706388486861143314622615183682417920801590980869209705394085218020655823699257928519030890040) (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (475075960658554334496706277539506738971259576858284762542847950658538542540537073354126278209650160600176359120311046994257833224743551219796990957959833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5338001785 : Int) * (535235087656785898863451070536444163676740898671857885767904792064362890520572953782442420480840104107573926025390625 : Int) * (475075960658554334496706277539506738971259576858284762542847950658538542540537073354126278209650160600176359120311046994257833224743551219796990957959833 : Int) = (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 555093815673 * 855848051707383184764249974922106645790463012529338225666598941991305477940496394650284843490840302248442158749525022460982551406202020325921 := rfl
  have hBridge31 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) = N3.frac (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625) (475075960658554334496706277539506738971259576858284762542847950658538542540537073354126278209650160600176359120311046994257833224743551219796990957959833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (555093815673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5338001785 : Int) * (5338001785 : Int) * (308129144198410500442929 : Int) = (28494263056663186225 : Int) * 555093815673 * 555093815673 := rfl
  have hBridge36 : (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) = N3.frac (28494263056663186225) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082P01LogY ^ 2) = (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogY) := pow_two q11EdgeS003G007082P01LogY
  have hBridge38 : (q11EdgeS003G007082P01LogY ^ 2) = N3.frac (28494263056663186225) (308129144198410500442929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 308129144198410500442929 - (28494263056663186225 : Int) * 1) * (308129144198410500442929 : Int) = (308100649935353837256704 : Int) * 1 * 308129144198410500442929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2)) = N3.frac (308100649935353837256704) (308129144198410500442929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (475075960658554334496706277539506738971259576858284762542847950658538542540537073354126278209650160600176359120311046994257833224743551219796990957959833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (308129144198410500442929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (475032027977567218546336122577881396593490858998453859442333627626350838968390635344917746124245804343707979437974799102250326958050358854069433829163008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (308100649935353837256704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 308129144198410500442929 * (475032027977567218546336122577881396593490858998453859442333627626350838968390635344917746124245804343707979437974799102250326958050358854069433829163008 : Int) = (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 475075960658554334496706277539506738971259576858284762542847950658538542540537073354126278209650160600176359120311046994257833224743551219796990957959833 * (308100649935353837256704 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))) = N3.frac (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625) (475032027977567218546336122577881396593490858998453859442333627626350838968390635344917746124245804343707979437974799102250326958050358854069433829163008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (475032027977567218546336122577881396593490858998453859442333627626350838968390635344917746124245804343707979437974799102250326958050358854069433829163008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * (237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 : Int) = (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 1 * 475032027977567218546336122577881396593490858998453859442333627626350838968390635344917746124245804343707979437974799102250326958050358854069433829163008 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2)))) = N3.frac (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625) (237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G007082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G007082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1120863634917 : Int) * 274877906944 - (280215908729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1120863634916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (280215908729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1120863634916 : Int) = (1 : Int) * 1099511627776 * (280215908729 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) / q11EdgeS003G007082P01LogDown) = N3.frac (1) (1120863634916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((253708023736066134088544062347039993706388486861143314622615183682417920801590980869209705394085218020655823699257928519030890040 : Int) * 237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 - (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981) * (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) = (351754231531032693737756093326163862252035228018572968324383036316590239754145606297668415058879597613821657534741818242941912607169877922978159781273595 : Int) * 13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 * 237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) = N3.frac (351754231531032693737756093326163862252035228018572968324383036316590239754145606297668415058879597613821657534741818242941912607169877922978159781273595) (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((351754231531032693737756093326163862252035228018572968324383036316590239754145606297668415058879597613821657534741818242941912607169877922978159781273595 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) * (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Int) = (12257252582736951588850608579697903442478322511974999379256317851073360132660147074779263971142630930731381478090044151214839616574873361510023755726366149499626077517111 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogK : Rat) * L2.lo)) = N3.frac (12257252582736951588850608579697903442478322511974999379256317851073360132660147074779263971142630930731381478090044151214839616574873361510023755726366149499626077517111) (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((253708023736066134088544062347039993706388486861143314622615183682417920801590980869209705394085218020655823699257928519030890040 : Int) * 237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 + (2857085853306554595495931285783699853259275080092881523495401875749622944486578006513400142186445034025815449142993111572265625 : Int) * 13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981) * (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) = (351754231531032693737756533317385271461442934391990979014160438244952574057900224589557280500813048546834660598363714955477152582749045943917341910179845 : Int) * 13191023475228131990503753876975226949905896603397477085232200259914440434044560093176728746978313777401232753581014037150830167981 * 237516013988783609273168061288940698296745429499226929721166813813175419484195317672458873062122902171853989718987399551125163479025179427034716914581504 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) = N3.frac (351754231531032693737756533317385271461442934391990979014160438244952574057900224589557280500813048546834660598363714955477152582749045943917341910179845) (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1120863634916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((351754231531032693737756533317385271461442934391990979014160438244952574057900224589557280500813048546834660598363714955477152582749045943917341910179845 : Int) * 1120863634916 + (1 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) * (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) = (351754231547349337892695984112440153035893374851773791996635536457107305006447328359197372515600468209196716548971096296930923449460012386047173338800133 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 * 1120863634916 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) / q11EdgeS003G007082P01LogDown)) = N3.frac (351754231547349337892695984112440153035893374851773791996635536457107305006447328359197372515600468209196716548971096296930923449460012386047173338800133) (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((351754231547349337892695984112440153035893374851773791996635536457107305006447328359197372515600468209196716548971096296930923449460012386047173338800133 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808) * (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Int) = (12257252582744731971098303242240508349805939217045350832660721202038572960547377667215462192376612516003662040236133802793959549349900729098993124056986159700013720570569 : Int) * 18288733077136337914033940719248433768849398071440473588529844663614507300283039460779333225783463467232757208362029765436637587884938815881673202422775808 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) / q11EdgeS003G007082P01LogDown)) + ((q11EdgeS003G007082P01LogK : Rat) * L2.hi)) = N3.frac (12257252582744731971098303242240508349805939217045350832660721202038572960547377667215462192376612516003662040236133802793959549349900729098993124056986159700013720570569) (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1545394099244 : Int) * 8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 ≤ (12257252582736951588850608579697903442478322511974999379256317851073360132660147074779263971142630930731381478090044151214839616574873361510023755726366149499626077517111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7360148692415512122806965316590267237247023792826411434392118466356506451307301819361361505534201681258737108359615315188901866320148821090826272343236394176672102875136 rfl
  have hInt114 : (12257252582736951588850608579697903442478322511974999379256317851073360132660147074779263971142630930731381478090044151214839616574873361510023755726366149499626077517111 : Int) * 1099511627776 < ((1545394099244 : Int)+1) * 8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360598815221672932941945930304776025639690222867478940997860258893025914626612108088500605454159423340622980161402601221848326267197644917204238760763605823327897124863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogK : Rat) * L2.lo))) = N3.frac (1545394099244) 1099511627776 := root129_rdn_cert (1545394099244 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1545394099246 : Int)-1) * 8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 < (12257252582744731971098303242240508349805939217045350832660721202038572960547377667215462192376612516003662040236133802793959549349900729098993124056986159700013720570569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7194021934660579102704590676728697484872148906215466284832316881672009739562527545882359582879989633670737740825443537776185414428817030485306919985177754080336668524543 rfl
  have hInt118 : (12257252582744731971098303242240508349805939217045350832660721202038572960547377667215462192376612516003662040236133802793959549349900729098993124056986159700013720570569 : Int) * 1099511627776 ≤ (1545394099246 : Int) * 8720747507637185055748911246895043262886714015693890375389978725249532365933913927449862110988361104599360088521017916410750192587346466008030511104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1526725572976605953044320570166345778014565109478424090557661843577522626371386381567502528108371470928622347695574378634564778158529435522723591118822245919663331475456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) / q11EdgeS003G007082P01LogDown)) + ((q11EdgeS003G007082P01LogK : Rat) * L2.hi))) = N3.frac (1545394099246) 1099511627776 := root129_rup_cert (1545394099246 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082P01LogPositive.lo = N3.frac (386348524811) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G007082P01LogPositive.hi = N3.frac (772697049623) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1545394099244 : Int) * 274877906944 = (386348524811 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogK : Rat) * L2.lo))) = q11EdgeS003G007082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1545394099246 : Int) * 549755813888 = (772697049623 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P01LogY * q11EdgeS003G007082P01LogP6) / ((1 : Rat) - (q11EdgeS003G007082P01LogY ^ 2))))) + ((q11EdgeS003G007082P01LogUp - q11EdgeS003G007082P01LogDown) / q11EdgeS003G007082P01LogDown)) + ((q11EdgeS003G007082P01LogK : Rat) * L2.hi))) = q11EdgeS003G007082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082P01LogValue : QI := ⟨((386348524811 : Rat) / 274877906944), ((772697049623 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P01LogValue_exact : logI q11EdgeS003G007082P01LogArgument = q11EdgeS003G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P01LogArgument q11EdgeS003G007082P01LogK q11EdgeS003G007082P01LogPositive q11EdgeS003G007082P01LogValue q11EdgeS003G007082P01LogK_exact q11EdgeS003G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01LogArgument = N3.frac (25978415984119252816769647556739111507819889) (6370884368967441550741825827273835506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6370884368967441550741825827273835506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6370884368967441550741825827273835506249999 rfl
  have hInt7 : (0 : Int) * 6370884368967441550741825827273835506250000 < (25978415984119252816769647556739111507819889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25978415984119252816769647556739111507819888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P01LogPositive.lo = N3.frac (386348524811) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G007082P01LogPositive.hi = N3.frac (772697049623) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082P01LogValue.lo = N3.frac (386348524811) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G007082P01LogValue.hi = N3.frac (772697049623) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (386348524811 : Int) * 274877906944 = (386348524811 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G007082P01LogPositive.lo = q11EdgeS003G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (772697049623 : Int) * 549755813888 = (772697049623 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082P01LogPositive.hi = q11EdgeS003G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P01AtanMagnitude : Rat := ((5065863117309453780583 : Rat) / 561646562175000000000)
def q11EdgeS003G007082P01AtanReduced : Rat := ((561646562175000000000 : Rat) / 5065863117309453780583)
def q11EdgeS003G007082P01AtanRatio : Rat := ((561646562175000000000 : Rat) / 5065863117309453780583)
def q11EdgeS003G007082P01AtanDown : Rat := ((121901621009 : Rat) / 1099511627776)
def q11EdgeS003G007082P01AtanUp : Rat := ((60950810505 : Rat) / 549755813888)
def q11EdgeS003G007082P01AtanIndex : Nat := 0
theorem q11EdgeS003G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P01AtanArgument = q11EdgeS003G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P01AtanArgument = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt5 : (0 : Int) * 561646562175000000000 ≤ (5065863117309453780583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5065863117309453780583 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P01AtanMagnitude = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hInt8 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5065863117309453780583 : Int) * 561646562175000000000 = (5065863117309453780583 : Int) * 561646562175000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P01AtanArgument = q11EdgeS003G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P01AtanMagnitude = q11EdgeS003G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P01AtanMagnitude = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt5 : (1 : Int) * 561646562175000000000 < (5065863117309453780583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4504216555134453780582 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 561646562175000000000 * (5065863117309453780583 : Int) = (561646562175000000000 : Int) * 1 * (5065863117309453780583 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P01AtanMagnitude) = N3.frac (561646562175000000000) (5065863117309453780583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P01AtanReduced = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hInt14 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (561646562175000000000 : Int) * 5065863117309453780583 = (561646562175000000000 : Int) * 5065863117309453780583 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P01AtanMagnitude) = q11EdgeS003G007082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P01AtanIndex_exact : atIdx q11EdgeS003G007082P01AtanReduced = q11EdgeS003G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P01AtanReduced = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5065863117309453780583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5065863117309453780582 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (561646562175000000000 : Int) * 8 < (1 : Int) * 5065863117309453780583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572690619909453780582 rfl
  have hBridge13 : q11EdgeS003G007082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G007082P01AtanIndex]
theorem q11EdgeS003G007082P01AtanRatio_exact : (q11EdgeS003G007082P01AtanReduced - (q11EdgeS003G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P01AtanReduced * ((q11EdgeS003G007082P01AtanIndex : Rat) / 4)) = q11EdgeS003G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P01AtanReduced = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G007082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G007082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G007082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((561646562175000000000 : Int) * 1 - (0 : Int) * 5065863117309453780583) * (5065863117309453780583 : Int) = (561646562175000000000 : Int) * 5065863117309453780583 * 1 := rfl
  have hBridge16 : (q11EdgeS003G007082P01AtanReduced - ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (561646562175000000000) (5065863117309453780583) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (561646562175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5065863117309453780583 * 1 := rfl
  have hBridge22 : (q11EdgeS003G007082P01AtanReduced * ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P01AtanReduced * ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (561646562175000000000 : Int) * 1 * (5065863117309453780583 : Int) = (561646562175000000000 : Int) * 5065863117309453780583 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P01AtanReduced - ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P01AtanReduced * ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (561646562175000000000) (5065863117309453780583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P01AtanRatio = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hInt35 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5065863117309453780583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (561646562175000000000 : Int) * 5065863117309453780583 = (561646562175000000000 : Int) * 5065863117309453780583 := rfl
  have hBridge38 : ((q11EdgeS003G007082P01AtanReduced - ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P01AtanReduced * ((q11EdgeS003G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P01AtanDown_exact : rdn q11EdgeS003G007082P01AtanRatio = q11EdgeS003G007082P01AtanDown := by
  have hBridge1 : q11EdgeS003G007082P01AtanRatio = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hInt2 : 0 < (5065863117309453780583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121901621009 : Int) * 5065863117309453780583 ≤ (561646562175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2100298439368890931753 rfl
  have hInt4 : (561646562175000000000 : Int) * 1099511627776 < ((121901621009 : Int)+1) * 5065863117309453780583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2965564677940562848829 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P01AtanRatio) = N3.frac (121901621009) 1099511627776 := root129_rdn_cert (121901621009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121901621009 : Int) * 1099511627776 = (121901621009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P01AtanRatio) = q11EdgeS003G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P01AtanUp_exact : rup q11EdgeS003G007082P01AtanRatio = q11EdgeS003G007082P01AtanUp := by
  have hBridge1 : q11EdgeS003G007082P01AtanRatio = N3.frac (561646562175000000000) (5065863117309453780583) := rfl
  have hInt2 : 0 < (5065863117309453780583 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121901621010 : Int)-1) * 5065863117309453780583 < (561646562175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100298439368890931752 rfl
  have hInt4 : (561646562175000000000 : Int) * 1099511627776 ≤ (121901621010 : Int) * 5065863117309453780583 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2965564677940562848830 rfl
  have hBridge5 : (rup q11EdgeS003G007082P01AtanRatio) = N3.frac (121901621010) 1099511627776 := root129_rup_cert (121901621010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P01AtanUp = N3.frac (60950810505) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121901621010 : Int) * 549755813888 = (60950810505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P01AtanRatio) = q11EdgeS003G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P01AtanH0 : Rat := ((1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G007082P01AtanH1 : Rat := ((349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G007082P01AtanH2 : Rat := ((173396626922503888607081761684767869671845890981205647822103821588177664499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G007082P01AtanH3 : Rat := ((143319296154500729884705651204726346015892720160255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P01AtanH4 : Rat := ((13164443968919324090165207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P01AtanP1 : Rat := ((14860005204621870178081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P01AtanP2 : Rat := ((220819754681389069781378855985434494652842561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P01AtanP3 : Rat := ((3281382703848766159067527096480516143651740831784610889681926105441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P01AtanP4 : Rat := ((48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P01AtanP5 : Rat := ((724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P01AtanP6 : Rat := ((10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P01AtanH6_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 6 0 = q11EdgeS003G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P01AtanH5_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 5 1 = q11EdgeS003G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14860005204621870178081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH6)) = q11EdgeS003G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 5 0 q11EdgeS003G007082P01AtanH6 q11EdgeS003G007082P01AtanH5 q11EdgeS003G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc38c0a08c4f573f : q11EdgeS003G007082P01AtanH4 = N3.frac (13164443968919324090165207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanH4_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 4 2 = q11EdgeS003G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH4 = N3.frac (13164443968919324090165207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc38c0a08c4f573f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14860005204621870178081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14860005204621870178081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH5) = N3.frac (-14860005204621870178081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14860005204621870178081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164443968919324090165207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH5)) = N3.frac (13164443968919324090165207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164443968919324090165207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164443968919324090165207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH5)) = q11EdgeS003G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 4 1 q11EdgeS003G007082P01AtanH5 q11EdgeS003G007082P01AtanH4 q11EdgeS003G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bb35d8235a08f4ab : q11EdgeS003G007082P01AtanH3 = N3.frac (143319296154500729884705651204726346015892720160255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanH3_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 3 3 = q11EdgeS003G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH3 = N3.frac (143319296154500729884705651204726346015892720160255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb35d8235a08f4ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH4 = N3.frac (13164443968919324090165207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc38c0a08c4f573f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14860005204621870178081 : Int) * (13164443968919324090165207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-195623705894094145351306747740810418577800227767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH4) = N3.frac (-195623705894094145351306747740810418577800227767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-195623705894094145351306747740810418577800227767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143319296154500729884705651204726346015892720160255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH4)) = N3.frac (143319296154500729884705651204726346015892720160255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143319296154500729884705651204726346015892720160255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143319296154500729884705651204726346015892720160255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH4)) = q11EdgeS003G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 3 2 q11EdgeS003G007082P01AtanH4 q11EdgeS003G007082P01AtanH3 q11EdgeS003G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7b86bd85553a5c8c : q11EdgeS003G007082P01AtanH2 = N3.frac (173396626922503888607081761684767869671845890981205647822103821588177664499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanH2_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 2 4 = q11EdgeS003G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH2 = N3.frac (173396626922503888607081761684767869671845890981205647822103821588177664499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b86bd85553a5c8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH3 = N3.frac (143319296154500729884705651204726346015892720160255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb35d8235a08f4ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14860005204621870178081 : Int) * (143319296154500729884705651204726346015892720160255 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-304246498111232004332938177756212679015002961896125806387038467958338665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH3) = N3.frac (-304246498111232004332938177756212679015002961896125806387038467958338665) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-304246498111232004332938177756212679015002961896125806387038467958338665 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173396626922503888607081761684767869671845890981205647822103821588177664499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH3)) = N3.frac (173396626922503888607081761684767869671845890981205647822103821588177664499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173396626922503888607081761684767869671845890981205647822103821588177664499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173396626922503888607081761684767869671845890981205647822103821588177664499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH3)) = q11EdgeS003G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 2 3 q11EdgeS003G007082P01AtanH3 q11EdgeS003G007082P01AtanH2 q11EdgeS003G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_facaaed52ddebb7b : q11EdgeS003G007082P01AtanH1 = N3.frac (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanH1_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 1 5 = q11EdgeS003G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH1 = N3.frac (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_facaaed52ddebb7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH2 = N3.frac (173396626922503888607081761684767869671845890981205647822103821588177664499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b86bd85553a5c8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14860005204621870178081 : Int) * (173396626922503888607081761684767869671845890981205647822103821588177664499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2576674778532284480674413502083639273032257509964710396087124523063822312670816749262259801646419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH2) = N3.frac (-2576674778532284480674413502083639273032257509964710396087124523063822312670816749262259801646419) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2576674778532284480674413502083639273032257509964710396087124523063822312670816749262259801646419 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH2)) = N3.frac (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH2)) = q11EdgeS003G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 1 4 q11EdgeS003G007082P01AtanH2 q11EdgeS003G007082P01AtanH1 q11EdgeS003G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6eeb7141c273802c : q11EdgeS003G007082P01AtanH0 = N3.frac (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanH0_exact : hsum (-q11EdgeS003G007082P01AtanDown ^ 2) 0 6 = q11EdgeS003G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge8 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (-14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P01AtanH0 = N3.frac (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eeb7141c273802c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P01AtanH1 = N3.frac (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_facaaed52ddebb7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-14860005204621870178081 : Int) * (349861186148417879114504168015892459636413988678882996645174740767602432441134874004526484542888621 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5198939047060670638141921365577193342455531607978840286706387676343820842288834586670725195510084851795150724623418516301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH1) = N3.frac (-5198939047060670638141921365577193342455531607978840286706387676343820842288834586670725195510084851795150724623418516301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5198939047060670638141921365577193342455531607978840286706387676343820842288834586670725195510084851795150724623418516301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH1)) = N3.frac (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P01AtanDown ^ 2)) * q11EdgeS003G007082P01AtanH1)) = q11EdgeS003G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P01AtanDown ^ 2) 0 5 q11EdgeS003G007082P01AtanH1 q11EdgeS003G007082P01AtanH0 q11EdgeS003G007082P01AtanH1_exact hBridge33
theorem q11EdgeS003G007082P01AtanP0_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bcfbe8074745308 : q11EdgeS003G007082P01AtanP1 = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP1_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP1 = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bcfbe8074745308
  have hBridge2 : q11EdgeS003G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP0 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14860005204621870178081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14860005204621870178081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP0 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 0 q11EdgeS003G007082P01AtanP0 q11EdgeS003G007082P01AtanP1 q11EdgeS003G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e139cf4cc0ac1824 : q11EdgeS003G007082P01AtanP2 = N3.frac (220819754681389069781378855985434494652842561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP2_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP2 = N3.frac (220819754681389069781378855985434494652842561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e139cf4cc0ac1824
  have hBridge2 : q11EdgeS003G007082P01AtanP1 = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bcfbe8074745308
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14860005204621870178081 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (220819754681389069781378855985434494652842561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP1 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (220819754681389069781378855985434494652842561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220819754681389069781378855985434494652842561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (220819754681389069781378855985434494652842561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP1 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 1 q11EdgeS003G007082P01AtanP1 q11EdgeS003G007082P01AtanP2 q11EdgeS003G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b056812c7e93b709 : q11EdgeS003G007082P01AtanP3 = N3.frac (3281382703848766159067527096480516143651740831784610889681926105441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP3_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP3 = N3.frac (3281382703848766159067527096480516143651740831784610889681926105441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b056812c7e93b709
  have hBridge2 : q11EdgeS003G007082P01AtanP2 = N3.frac (220819754681389069781378855985434494652842561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e139cf4cc0ac1824
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220819754681389069781378855985434494652842561 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3281382703848766159067527096480516143651740831784610889681926105441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP2 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (3281382703848766159067527096480516143651740831784610889681926105441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3281382703848766159067527096480516143651740831784610889681926105441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3281382703848766159067527096480516143651740831784610889681926105441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP2 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 2 q11EdgeS003G007082P01AtanP2 q11EdgeS003G007082P01AtanP3 q11EdgeS003G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f18536e9a102104a : q11EdgeS003G007082P01AtanP4 = N3.frac (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP4_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP4 = N3.frac (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f18536e9a102104a
  have hBridge2 : q11EdgeS003G007082P01AtanP3 = N3.frac (3281382703848766159067527096480516143651740831784610889681926105441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b056812c7e93b709
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3281382703848766159067527096480516143651740831784610889681926105441 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP3 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP3 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 3 q11EdgeS003G007082P01AtanP3 q11EdgeS003G007082P01AtanP4 q11EdgeS003G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9703031b79ec6f10 : q11EdgeS003G007082P01AtanP5 = N3.frac (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP5_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP5 = N3.frac (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9703031b79ec6f10
  have hBridge2 : q11EdgeS003G007082P01AtanP4 = N3.frac (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f18536e9a102104a
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48761364057548849999116889936542929427663511766578109876496046870598503947601677453038721 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP4 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP4 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 4 q11EdgeS003G007082P01AtanP4 q11EdgeS003G007082P01AtanP5 q11EdgeS003G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_624f216d4cf58810 : q11EdgeS003G007082P01AtanP6 = N3.frac (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanP6_exact : (q11EdgeS003G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P01AtanP6 = N3.frac (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_624f216d4cf58810
  have hBridge2 : q11EdgeS003G007082P01AtanP5 = N3.frac (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9703031b79ec6f10
  have hBridge3 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121901621009 : Int) * (121901621009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14860005204621870178081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P01AtanDown ^ 2) = (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanDown) := pow_two q11EdgeS003G007082P01AtanDown
  have hBridge10 : (q11EdgeS003G007082P01AtanDown ^ 2) = N3.frac (14860005204621870178081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724594123679637704621032755942630738102057354724948469507242821875414664839687084684232096324079595942858474401 : Int) * (14860005204621870178081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P01AtanP5 * (q11EdgeS003G007082P01AtanDown ^ 2)) = N3.frac (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P01AtanP5 * (q11EdgeS003G007082P01AtanDown ^ 2)) = q11EdgeS003G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P01AtanDown ^ 2) 5 q11EdgeS003G007082P01AtanP5 q11EdgeS003G007082P01AtanP6 q11EdgeS003G007082P01AtanP5_exact hBridge19
def q11EdgeS003G007082P01AtanSeries : QI := ⟨((2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Rat) / (6435 * 2 ^ 520)), ((2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G007082P01AtanShifted : QI := ⟨((2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Rat) / (6435 * 2 ^ 520)), ((2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G007082P01AtanPositive : QI := ⟨((615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Rat) / (122737884521484375 * 2 ^ 520)), ((615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G007082P01AtanValue : QI := ⟨((802851510701 : Rat) / 549755813888), ((401425755351 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_dbcce2fbd8680651 : q11EdgeS003G007082P01AtanSeries.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f10cd301be2f9617 : q11EdgeS003G007082P01AtanSeries.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanSeries_exact : atser q11EdgeS003G007082P01AtanRatio = q11EdgeS003G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P01AtanRatio q11EdgeS003G007082P01AtanDown q11EdgeS003G007082P01AtanUp q11EdgeS003G007082P01AtanH0 q11EdgeS003G007082P01AtanP6 q11EdgeS003G007082P01AtanSeries
    q11EdgeS003G007082P01AtanDown_exact q11EdgeS003G007082P01AtanUp_exact q11EdgeS003G007082P01AtanH0_exact q11EdgeS003G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01AtanDown = N3.frac (121901621009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P01AtanUp = N3.frac (60950810505) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082P01AtanH0 = N3.frac (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eeb7141c273802c
  have hBridge7 : q11EdgeS003G007082P01AtanP6 = N3.frac (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_624f216d4cf58810
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121901621009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121901621009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G007082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (121901621009 : Int) * (1273014750605959081241538068775913684450748835842486798564469993811276752056047556755003724678158141708976919401886590704819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (155182561667234277018467814848167206509612000913118780938691746438534834099548770790028881910100214290775420002057118139697947927942371 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) = N3.frac (155182561667234277018467814848167206509612000913118780938691746438534834099548770790028881910100214290775420002057118139697947927942371) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121901621009 : Int) * (10767472449117839396232264039528198410203111362442359124644743140266324451134638984158852784788551207614885540051764707379929849804481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) = N3.frac (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat)) = N3.frac (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((155182561667234277018467814848167206509612000913118780938691746438534834099548770790028881910100214290775420002057118139697947927942371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) - ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat))) = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((155182561667234277018467814848167206509612000913118780938691746438534834099548770790028881910100214290775420002057118139697947927942371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1312572345717211894460434833484585837769136000017070098620316470048898010567644701478969226823518209512859051930304511600669993923872135611941329 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2438854672195615860315835149175245177079644675677691474773711742109264876842257797481906351376079021421025310358055222095099657820677921094943751789952326140703 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) + ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat))) = N3.frac (2438854672195615860315835149175245177079644675677691474773711742109264876842257797481906351376079021421025310358055222095099657820677921094943751789952326140703) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60950810505 : Int) * 1099511627776 - (121901621009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G007082P01AtanUp - q11EdgeS003G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2438854672195615860315835149175245177079644675677691474773711742109264876842257797481906351376079021421025310358055222095099657820677921094943751789952326140703 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) + ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P01AtanUp - q11EdgeS003G007082P01AtanDown)) = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G007082P01AtanSeries.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbcce2fbd8680651
  have hBridge52 : q11EdgeS003G007082P01AtanSeries.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f10cd301be2f9617
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) - ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat))) = q11EdgeS003G007082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanH0) + ((q11EdgeS003G007082P01AtanDown * q11EdgeS003G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P01AtanUp - q11EdgeS003G007082P01AtanDown)) = q11EdgeS003G007082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9e6fb3dfff1d26b : q11EdgeS003G007082P01AtanShifted.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64c904c745f991ce : q11EdgeS003G007082P01AtanShifted.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanShifted_exact : atanS q11EdgeS003G007082P01AtanReduced = q11EdgeS003G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P01AtanReduced q11EdgeS003G007082P01AtanRatio q11EdgeS003G007082P01AtanIndex q11EdgeS003G007082P01AtanSeries q11EdgeS003G007082P01AtanShifted
    q11EdgeS003G007082P01AtanIndex_exact q11EdgeS003G007082P01AtanRatio_exact q11EdgeS003G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01AtanSeries.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbcce2fbd8680651
  have hBridge5 : q11EdgeS003G007082P01AtanSeries.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f10cd301be2f9617
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G007082P01AtanSeries.lo) = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G007082P01AtanSeries.hi) = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G007082P01AtanShifted.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e6fb3dfff1d26b
  have hBridge17 : q11EdgeS003G007082P01AtanShifted.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64c904c745f991ce
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G007082P01AtanSeries.lo) = q11EdgeS003G007082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G007082P01AtanSeries.hi) = q11EdgeS003G007082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G007082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_22dd92ad627eb519 : q11EdgeS003G007082P01AtanPositive.lo = N3.frac (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_165be5e04698c408 : q11EdgeS003G007082P01AtanPositive.hi = N3.frac (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P01AtanPositive_exact : atanP q11EdgeS003G007082P01AtanMagnitude = q11EdgeS003G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P01AtanMagnitude q11EdgeS003G007082P01AtanReduced q11EdgeS003G007082P01AtanShifted q11EdgeS003G007082P01AtanPositive
    q11EdgeS003G007082P01AtanReduced_exact q11EdgeS003G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01AtanMagnitude = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt7 : (1 : Int) * 561646562175000000000 < (5065863117309453780583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4504216555134453780582 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P01AtanShifted.lo = N3.frac (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e6fb3dfff1d26b
  have hBridge24 : q11EdgeS003G007082P01AtanShifted.hi = N3.frac (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64c904c745f991ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2438854672215704312237118559184185755253363700855183703821760831465043551877447064621211543141553191194238881192468708396865909439010128818439971905898303423263 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P01AtanShifted.hi) = N3.frac (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2438854672194316413693575109399729346594494935698300030133694842711630763536909388451444383121614841886470027330637491633688656354193257800959118375696504224993 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P01AtanShifted.lo) = N3.frac (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P01AtanPositive.lo = N3.frac (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dd92ad627eb519
  have hBridge46 : q11EdgeS003G007082P01AtanPositive.hi = N3.frac (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_165be5e04698c408
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P01AtanShifted.hi) = q11EdgeS003G007082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P01AtanShifted.lo) = q11EdgeS003G007082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P01AtanValue_exact : atanI q11EdgeS003G007082P01AtanArgument = q11EdgeS003G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P01AtanArgument q11EdgeS003G007082P01AtanMagnitude q11EdgeS003G007082P01AtanPositive q11EdgeS003G007082P01AtanValue
    q11EdgeS003G007082P01AtanMagnitude_exact q11EdgeS003G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01AtanArgument = N3.frac (5065863117309453780583) (561646562175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt7 : (0 : Int) * 561646562175000000000 ≤ (5065863117309453780583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5065863117309453780583 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P01AtanPositive.lo = N3.frac (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22dd92ad627eb519
  have hBridge10 : q11EdgeS003G007082P01AtanPositive.hi = N3.frac (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_165be5e04698c408
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1605703021402 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170548958576085479117276622410865030068867541996009161151450663550392413111422155772322854988514960331360767213177677222641590002193218169096314688057959268587535535676850176 rfl
  have hInt13 : (615236052423509897784569673824409975970019813311518402908556983374119778190399300026236221041441504495798558443963097448253478274279920073936769334850838014709329419627999901 : Int) * 1099511627776 < ((1605703021402 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250736412660147979553420891570846980821414289329733277255048935523580006485859459441154005893828904693958349034039303916244670915262231916867066812694731931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P01AtanPositive.lo) = N3.frac (1605703021402) 1099511627776 := root129_rdn_cert (1605703021402 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1605703021404 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197800331719785169901139869617657728798218272039136443708749106136041648842509918789865441021273914652795263200047007491190592774685452874199034589710122083696921888300204031 rfl
  have hInt17 : (615236052423917839577133701270046870052063272140675385083828742963209519212779577794741595682532815779793052540356155594088868508165252550002463257125374923919625758284107107 : Int) * 1099511627776 ≤ (1605703021404 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 223485039516448288769557644364054282092063559286605994697750492937930770754771696423611419861069950372523853047169973647695668142769997211764346911042569116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G007082P01AtanPositive.hi) = N3.frac (1605703021404) 1099511627776 := root129_rup_cert (1605703021404 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P01AtanValue.lo = N3.frac (802851510701) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082P01AtanValue.hi = N3.frac (401425755351) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605703021402 : Int) * 549755813888 = (802851510701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P01AtanPositive.lo) = q11EdgeS003G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605703021404 : Int) * 274877906944 = (401425755351 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P01AtanPositive.hi) = q11EdgeS003G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P01 : EV := ⟨⟨((-298629989513 : Rat) / 1099511627776), ((-149314994755 : Rat) / 549755813888)⟩, ⟨((386348524811 : Rat) / 549755813888), ((772697049623 : Rat) / 1099511627776)⟩, ⟨((802851510701 : Rat) / 549755813888), ((401425755351 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G007082P01AtU_exact : edge q11EdgeS003G007082P01U q11EdgeS003G007082Y = q11EdgeS003G007082P01 := by
  refine q11Edge082_exact q11EdgeS003G007082P01U q11EdgeS003G007082Y q11EdgeS003G007082P01LogArgument q11EdgeS003G007082P01AtanArgument q11EdgeS003G007082P01LogValue q11EdgeS003G007082P01AtanValue q11EdgeS003G007082P01
    q11EdgeS003G007082P01LogArgument_exact q11EdgeS003G007082P01AtanArgument_exact q11EdgeS003G007082P01LogValue_exact q11EdgeS003G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P01U = N3.frac (5065863117309453780583) (2524061086615663022500) := rfl
  have hBridge5 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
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
  have hInt17 : 0 < (2524061086615663022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2524061086615663022499 rfl
  have hInt18 : (0 : Int) * 2524061086615663022500 ≤ (5065863117309453780583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5065863117309453780583 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P01LogValue.lo = N3.frac (386348524811) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G007082P01LogValue.hi = N3.frac (772697049623) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (386348524811 : Int) * (549755813888 : Int) = (386348524811 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) = N3.frac (386348524811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (772697049623 : Int) * (1099511627776 : Int) = (772697049623 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) = N3.frac (772697049623) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P01AtanValue.lo = N3.frac (802851510701) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082P01AtanValue.hi = N3.frac (401425755351) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((386348524811 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163407289077 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-163407289077) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5065863117309453780583 : Int) * (-163407289077 : Int) * (1387617256975423488383233556480000 : Int) = (-827798958834698276388696810591891 : Int) * 2524061086615663022500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-827798958834698276388696810591891) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (802851510701 : Int) * (4336303928048198401197604864 : Int) = (1409121221631943357295859375 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.lo) = N3.frac (1409121221631943357295859375) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-827798958834698276388696810591891 : Int) * 4336303928048198401197604864 + (1409121221631943357295859375 : Int) * 1387617256975423488383233556480000) * (1387617256975423488383233556480000 : Int) = (-376880167912476402054021810591891 : Int) * 1387617256975423488383233556480000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.lo)) = N3.frac (-376880167912476402054021810591891) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((772697049623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-326814578153 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-326814578153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5065863117309453780583 : Int) * (-326814578153 : Int) * (2775234513950846976766467112960000 : Int) = (-1655597917664330689660084167403199 : Int) * 2524061086615663022500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1655597917664330689660084167403199) (2775234513950846976766467112960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (401425755351 : Int) * (2168151964024099200598802432 : Int) = (704560610816849251401328125 : Int) * 1009624434646265209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.hi) = N3.frac (704560610816849251401328125) (2168151964024099200598802432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2168151964024099200598802432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1655597917664330689660084167403199 : Int) * 2168151964024099200598802432 + (704560610816849251401328125 : Int) * 2775234513950846976766467112960000) * (2775234513950846976766467112960000 : Int) = (-753760335818763647866384167403199 : Int) * 2775234513950846976766467112960000 * 2168151964024099200598802432 := rfl
  have hBridge77 : ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.hi)) = N3.frac (-753760335818763647866384167403199) (2775234513950846976766467112960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1387617256975423488383233556480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-298629989513 : Int) * 1387617256975423488383233556480000 ≤ (-376880167912476402054021810591891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689409713013563445355261758275584 rfl
  have hInt80 : (-376880167912476402054021810591891 : Int) * 1099511627776 < ((-298629989513 : Int)+1) * 1387617256975423488383233556480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698207543961860043027971798204415 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.lo))) = N3.frac (-298629989513) 1099511627776 := root129_rdn_cert (-298629989513 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2775234513950846976766467112960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-298629989510 : Int)-1) * 2775234513950846976766467112960000 < (-753760335818763647866384167403199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2633399651952409386925440762904575 rfl
  have hInt84 : (-753760335818763647866384167403199 : Int) * 1099511627776 ≤ (-298629989510 : Int) * 2775234513950846976766467112960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141834861998437589841026350055424 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.hi))) = N3.frac (-298629989510) 1099511627776 := root129_rup_cert (-298629989510 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P01.g.lo = N3.frac (-298629989513) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-298629989513 : Int) * 1099511627776 = (-298629989513 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.lo))) = q11EdgeS003G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P01.g.hi = N3.frac (-149314994755) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-298629989510 : Int) * 549755813888 = (-149314994755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P01AtanValue.hi))) = q11EdgeS003G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P01.l.lo = N3.frac (386348524811) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (386348524811 : Int) * 549755813888 = (386348524811 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.lo) = q11EdgeS003G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P01.l.hi = N3.frac (772697049623) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (772697049623 : Int) * 1099511627776 = (772697049623 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P01LogValue.hi) = q11EdgeS003G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P01.a.lo = N3.frac (802851510701) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (802851510701 : Int) * 549755813888 = (802851510701 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082P01AtanValue.lo = q11EdgeS003G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P01.a.hi = N3.frac (401425755351) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (401425755351 : Int) * 274877906944 = (401425755351 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G007082P01AtanValue.hi = q11EdgeS003G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P01_exact : edge (q11EdgeS003G007082X - pinnedEdge 1) q11EdgeS003G007082Y = q11EdgeS003G007082P01 := by
  rw [q11EdgeS003G007082P01U_exact]
  exact q11EdgeS003G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
