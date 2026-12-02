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
def q11EdgeS003G007082P05U : Rat := ((3803832574001622269333 : Rat) / 2524061086615663022500)
def q11EdgeS003G007082P05LogArgument : Rat := ((14784589111838803298595960938041788792264889 : Rat) / 6370884368967441550741825827273835506250000)
def q11EdgeS003G007082P05AtanArgument : Rat := ((3803832574001622269333 : Rat) / 561646562175000000000)
theorem q11EdgeS003G007082P05U_exact : q11EdgeS003G007082X - pinnedEdge 5 = q11EdgeS003G007082P05U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (28 : Int) * 5048122173231326045000) * (2524061086615663022500 : Int) = (3803832574001622269333 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 5) = N3.frac (3803832574001622269333) (2524061086615663022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P05U = N3.frac (3803832574001622269333) (2524061086615663022500) := rfl
  have hInt9 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3803832574001622269333 : Int) * 2524061086615663022500 = (3803832574001622269333 : Int) * 2524061086615663022500 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 5) = q11EdgeS003G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P05LogArgument_exact : q11EdgeS003G007082P05U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P05LogArgument := by
  have hBridge1 : q11EdgeS003G007082P05U = N3.frac (3803832574001622269333) (2524061086615663022500) := rfl
  have hInt2 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3803832574001622269333 : Int) * (3803832574001622269333 : Int) * (6370884368967441550741825827273835506250000 : Int) = (14469142251035807157865335938041788792264889 : Int) * 2524061086615663022500 * 2524061086615663022500 := rfl
  have hBridge6 : (q11EdgeS003G007082P05U * q11EdgeS003G007082P05U) = N3.frac (14469142251035807157865335938041788792264889) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05U ^ 2) = (q11EdgeS003G007082P05U * q11EdgeS003G007082P05U) := pow_two q11EdgeS003G007082P05U
  have hBridge8 : (q11EdgeS003G007082P05U ^ 2) = N3.frac (14469142251035807157865335938041788792264889) (6370884368967441550741825827273835506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14469142251035807157865335938041788792264889 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 6370884368967441550741825827273835506250000) * (6370884368967441550741825827273835506250000 : Int) = (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P05U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P05LogArgument = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := rfl
  have hInt23 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 = (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 := rfl
  have hBridge26 : ((q11EdgeS003G007082P05U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P05AtanArgument_exact : q11EdgeS003G007082P05U / q11EdgeS003G007082Y = q11EdgeS003G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P05U = N3.frac (3803832574001622269333) (2524061086615663022500) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3803832574001622269333 : Int) * 1009624434646265209 * (561646562175000000000 : Int) = (3803832574001622269333 : Int) * 2524061086615663022500 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P05U / q11EdgeS003G007082Y) = N3.frac (3803832574001622269333) (561646562175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P05AtanArgument = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hInt10 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3803832574001622269333 : Int) * 561646562175000000000 = (3803832574001622269333 : Int) * 561646562175000000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P05U / q11EdgeS003G007082Y) = q11EdgeS003G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P05LogK : Int := 1
def q11EdgeS003G007082P05LogDown : Rat := ((39868453447 : Rat) / 34359738368)
def q11EdgeS003G007082P05LogUp : Rat := ((1275790510305 : Rat) / 1099511627776)
def q11EdgeS003G007082P05LogY : Rat := ((5508715079 : Rat) / 74228191815)
theorem q11EdgeS003G007082P05LogK_exact : logRed q11EdgeS003G007082P05LogArgument = q11EdgeS003G007082P05LogK := by
  have hBridge1 : q11EdgeS003G007082P05LogArgument = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := rfl
  have hInt2 : (6370884368967441550741825827273835506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1554968986958540570694716816052109218044009 : Int) * 14784589111838803298595960938041788792264889 + (-3608537876753251969558160703263055304644574 : Int) * 6370884368967441550741825827273835506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P05LogArgument.num = (14784589111838803298595960938041788792264889 : Int) ∧ q11EdgeS003G007082P05LogArgument.den = (6370884368967441550741825827273835506250000 : Nat) := N3.canonical hInt2 (1554968986958540570694716816052109218044009) (-3608537876753251969558160703263055304644574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14784589111838803298595960938041788792264889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14784589111838803298595960938041788792264889 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14784589111838803298595960938041788792264889 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6370884368967441550741825827273835506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6370884368967441550741825827273835506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6370884368967441550741825827273835506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12741768737934883101483651654547671012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14784589111838803298595960938041788792264889 : Int) * 1 * (12741768737934883101483651654547671012500000 : Int) = (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P05LogArgument / pow2z (1 : Int)) = N3.frac (14784589111838803298595960938041788792264889) (12741768737934883101483651654547671012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12741768737934883101483651654547671012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12741768737934883101483651654547671012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14784589111838803298595960938041788792264889 : Int) * 3 ≤ (4 : Int) * 12741768737934883101483651654547671012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6613307616223122510146723804065317673205333 rfl
  have hBridge42 : (q11EdgeS003G007082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12741768737934883101483651654547671012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12741768737934883101483651654547671012499999 rfl
  have hInt45 : (2 : Int) * 12741768737934883101483651654547671012500000 ≤ (14784589111838803298595960938041788792264889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18870229859646643692820579505030024351794667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G007082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14784589111838803298595960938041788792264889 : Int) - (Nat.log2 6370884368967441550741825827273835506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G007082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G007082P05LogDown_exact : rdn (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK) = q11EdgeS003G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogArgument = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := rfl
  have hInt10 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12741768737934883101483651654547671012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14784589111838803298595960938041788792264889 : Int) * 1 * (12741768737934883101483651654547671012500000 : Int) = (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK) = N3.frac (14784589111838803298595960938041788792264889) (12741768737934883101483651654547671012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12741768737934883101483651654547671012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275790510304 : Int) * 12741768737934883101483651654547671012500000 ≤ (14784589111838803298595960938041788792264889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11710172194709022456491953561877859361956864 rfl
  have hInt18 : (14784589111838803298595960938041788792264889 : Int) * 1099511627776 < ((1275790510304 : Int)+1) * 12741768737934883101483651654547671012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031596543225860644991698092669811650543135 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK)) = N3.frac (1275790510304) 1099511627776 := root129_rdn_cert (1275790510304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P05LogDown = N3.frac (39868453447) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275790510304 : Int) * 34359738368 = (39868453447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK)) = q11EdgeS003G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P05LogUp_exact : rup (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK) = q11EdgeS003G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogArgument = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := rfl
  have hInt10 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12741768737934883101483651654547671012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14784589111838803298595960938041788792264889 : Int) * 1 * (12741768737934883101483651654547671012500000 : Int) = (14784589111838803298595960938041788792264889 : Int) * 6370884368967441550741825827273835506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK) = N3.frac (14784589111838803298595960938041788792264889) (12741768737934883101483651654547671012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12741768737934883101483651654547671012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275790510305 : Int)-1) * 12741768737934883101483651654547671012500000 < (14784589111838803298595960938041788792264889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11710172194709022456491953561877859361956863 rfl
  have hInt18 : (14784589111838803298595960938041788792264889 : Int) * 1099511627776 ≤ (1275790510305 : Int) * 12741768737934883101483651654547671012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031596543225860644991698092669811650543136 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK)) = N3.frac (1275790510305) 1099511627776 := root129_rup_cert (1275790510305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P05LogUp = N3.frac (1275790510305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275790510305 : Int) * 1099511627776 = (1275790510305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P05LogArgument / pow2z q11EdgeS003G007082P05LogK)) = q11EdgeS003G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P05LogY_exact : logCoordinate q11EdgeS003G007082P05LogDown = q11EdgeS003G007082P05LogY := by
  have hBridge1 : q11EdgeS003G007082P05LogDown = N3.frac (39868453447) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((39868453447 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (5508715079 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P05LogDown - (1 : Rat)) = N3.frac (5508715079) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((39868453447 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (74228191815 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P05LogDown + (1 : Rat)) = N3.frac (74228191815) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5508715079 : Int) * 34359738368 * (74228191815 : Int) = (5508715079 : Int) * 34359738368 * (74228191815 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P05LogDown - (1 : Rat)) / (q11EdgeS003G007082P05LogDown + (1 : Rat))) = N3.frac (5508715079) (74228191815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P05LogDown = ((q11EdgeS003G007082P05LogDown - (1 : Rat)) / (q11EdgeS003G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P05LogDown = N3.frac (5508715079) (74228191815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt23 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5508715079 : Int) * 74228191815 = (5508715079 : Int) * 74228191815 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P05LogDown = q11EdgeS003G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P05LogH0 : Rat := ((6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164 : Rat) / 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875)
def q11EdgeS003G007082P05LogH1 : Rat := ((376719768815525926006426951711970450828309656516638721686649865866758953166035668209329 : Rat) / 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875)
def q11EdgeS003G007082P05LogH2 : Rat := ((41049318068822597152076021720839342804298132636285136604560890144 : Rat) / 204438866237008948519830787097517143907205323243324291940225171875)
def q11EdgeS003G007082P05LogH3 : Rat := ((37264084818770536951051562990342574120279263 : Rat) / 259730972196298162478203507932554279335333125)
def q11EdgeS003G007082P05LogH4 : Rat := ((751619537503249144724 : Rat) / 6734229895707640326275)
def q11EdgeS003G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P05LogP1 : Rat := ((30345941821601976241 : Rat) / 5509824460124432994225)
def q11EdgeS003G007082P05LogP2 : Rat := ((920876185040051868015382925116728490081 : Rat) / 30358165581385499510439371057051798883350625)
def q11EdgeS003G007082P05LogP3 : Rat := ((27944855136124190125914011836581970737288554280177566165521 : Rat) / 167268163284825503334407007625241299560440719017265329769275140625)
def q11EdgeS003G007082P05LogP4 : Rat := ((848012948173919847841862850922788877025898064508273918846184074246590115386561 : Rat) / 921618217466819183499774339095504011143934703613751491300648550740037621655826687890625)
def q11EdgeS003G007082P05LogP5 : Rat := ((25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201 : Rat) / 5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625)
def q11EdgeS003G007082P05LogP6 : Rat := ((780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441 : Rat) / 27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625)
theorem q11EdgeS003G007082P05LogH6_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 6 0 = q11EdgeS003G007082P05LogH6 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P05LogH5_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 5 1 = q11EdgeS003G007082P05LogH5 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5509824460124432994225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH6)) = q11EdgeS003G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 5 0 q11EdgeS003G007082P05LogH6 q11EdgeS003G007082P05LogH5 q11EdgeS003G007082P05LogH6_exact hBridge32
theorem q11EdgeS003G007082P05LogH4_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 4 2 = q11EdgeS003G007082P05LogH4 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH4 = N3.frac (751619537503249144724) (6734229895707640326275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60608069061368762936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (1 : Int) * (60608069061368762936475 : Int) = (30345941821601976241 : Int) * 5509824460124432994225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH5) = N3.frac (30345941821601976241) (60608069061368762936475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60608069061368762936475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6734229895707640326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60608069061368762936475 + (30345941821601976241 : Int) * 9) * (6734229895707640326275 : Int) = (751619537503249144724 : Int) * 9 * 60608069061368762936475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH5)) = N3.frac (751619537503249144724) (6734229895707640326275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6734229895707640326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6734229895707640326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (751619537503249144724 : Int) * 6734229895707640326275 = (751619537503249144724 : Int) * 6734229895707640326275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH5)) = q11EdgeS003G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 4 1 q11EdgeS003G007082P05LogH5 q11EdgeS003G007082P05LogH4 q11EdgeS003G007082P05LogH5_exact hBridge32
theorem q11EdgeS003G007082P05LogH3_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 3 3 = q11EdgeS003G007082P05LogH3 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH3 = N3.frac (37264084818770536951051562990342574120279263) (259730972196298162478203507932554279335333125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH4 = N3.frac (751619537503249144724) (6734229895707640326275) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6734229895707640326275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37104424599471166068314786847507754190761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (751619537503249144724 : Int) * (37104424599471166068314786847507754190761875 : Int) = (22808602757052983248110877547831418502484 : Int) * 5509824460124432994225 * 6734229895707640326275 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH4) = N3.frac (22808602757052983248110877547831418502484) (37104424599471166068314786847507754190761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37104424599471166068314786847507754190761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259730972196298162478203507932554279335333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37104424599471166068314786847507754190761875 + (22808602757052983248110877547831418502484 : Int) * 7) * (259730972196298162478203507932554279335333125 : Int) = (37264084818770536951051562990342574120279263 : Int) * 7 * 37104424599471166068314786847507754190761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH4)) = N3.frac (37264084818770536951051562990342574120279263) (259730972196298162478203507932554279335333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259730972196298162478203507932554279335333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259730972196298162478203507932554279335333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37264084818770536951051562990342574120279263 : Int) * 259730972196298162478203507932554279335333125 = (37264084818770536951051562990342574120279263 : Int) * 259730972196298162478203507932554279335333125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH4)) = q11EdgeS003G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 3 2 q11EdgeS003G007082P05LogH4 q11EdgeS003G007082P05LogH3 q11EdgeS003G007082P05LogH4_exact hBridge32
theorem q11EdgeS003G007082P05LogH2_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 2 4 = q11EdgeS003G007082P05LogH2 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH2 = N3.frac (41049318068822597152076021720839342804298132636285136604560890144) (204438866237008948519830787097517143907205323243324291940225171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH3 = N3.frac (37264084818770536951051562990342574120279263) (259730972196298162478203507932554279335333125) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259730972196298162478203507932554279335333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (37264084818770536951051562990342574120279263 : Int) * (204438866237008948519830787097517143907205323243324291940225171875 : Int) = (161544821420807448109864301335914022857067987620278216515855769 : Int) * 5509824460124432994225 * 259730972196298162478203507932554279335333125 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH3) = N3.frac (161544821420807448109864301335914022857067987620278216515855769) (204438866237008948519830787097517143907205323243324291940225171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204438866237008948519830787097517143907205323243324291940225171875 + (161544821420807448109864301335914022857067987620278216515855769 : Int) * 5) * (204438866237008948519830787097517143907205323243324291940225171875 : Int) = (41049318068822597152076021720839342804298132636285136604560890144 : Int) * 5 * 204438866237008948519830787097517143907205323243324291940225171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH3)) = N3.frac (41049318068822597152076021720839342804298132636285136604560890144) (204438866237008948519830787097517143907205323243324291940225171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41049318068822597152076021720839342804298132636285136604560890144 : Int) * 204438866237008948519830787097517143907205323243324291940225171875 = (41049318068822597152076021720839342804298132636285136604560890144 : Int) * 204438866237008948519830787097517143907205323243324291940225171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH3)) = q11EdgeS003G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 2 3 q11EdgeS003G007082P05LogH3 q11EdgeS003G007082P05LogH2 q11EdgeS003G007082P05LogH3_exact hBridge32
theorem q11EdgeS003G007082P05LogH1_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 1 5 = q11EdgeS003G007082P05LogH1 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH1 = N3.frac (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329) (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH2 = N3.frac (41049318068822597152076021720839342804298132636285136604560890144) (204438866237008948519830787097517143907205323243324291940225171875) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204438866237008948519830787097517143907205323243324291940225171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (41049318068822597152076021720839342804298132636285136604560890144 : Int) * (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) = (1245680217932925321333702450839187028928851340665891897496752602299181380328499068704 : Int) * 5509824460124432994225 * 204438866237008948519830787097517143907205323243324291940225171875 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH2) = N3.frac (1245680217932925321333702450839187028928851340665891897496752602299181380328499068704) (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 + (1245680217932925321333702450839187028928851340665891897496752602299181380328499068704 : Int) * 3) * (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) = (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329 : Int) * 3 * 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH2)) = N3.frac (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329) (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329 : Int) * 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 = (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329 : Int) * 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH2)) = q11EdgeS003G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 1 4 q11EdgeS003G007082P05LogH2 q11EdgeS003G007082P05LogH1 q11EdgeS003G007082P05LogH2_exact hBridge32
theorem q11EdgeS003G007082P05LogH0_exact : hsum (q11EdgeS003G007082P05LogY ^ 2) 0 6 = q11EdgeS003G007082P05LogH0 := by
  have hBridge1 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt2 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge6 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge8 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P05LogH0 = N3.frac (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164) (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P05LogH1 = N3.frac (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329) (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875) := rfl
  have hInt19 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30345941821601976241 : Int) * (376719768815525926006426951711970450828309656516638721686649865866758953166035668209329 : Int) * (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) = (11431916187523296182450142468113224688339686583119113350192775153626095596745007902171142283868684072552289 : Int) * 5509824460124432994225 * 1126422265792779002055279747783393791398142415527918489367459339793379315357121507421875 := rfl
  have hBridge23 : ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH1) = N3.frac (11431916187523296182450142468113224688339686583119113350192775153626095596745007902171142283868684072552289) (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 + (11431916187523296182450142468113224688339686583119113350192775153626095596745007902171142283868684072552289 : Int) * 1) * (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) = (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164 : Int) * 1 * 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH1)) = N3.frac (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164) (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164 : Int) * 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 = (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164 : Int) * 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P05LogY ^ 2) * q11EdgeS003G007082P05LogH1)) = q11EdgeS003G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 0 5 q11EdgeS003G007082P05LogH1 q11EdgeS003G007082P05LogH0 q11EdgeS003G007082P05LogH1_exact hBridge32
theorem q11EdgeS003G007082P05LogP0_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P05LogP0 := by
  have hBridge1 : q11EdgeS003G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P05LogP1_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P05LogP1 := by
  have hBridge1 : q11EdgeS003G007082P05LogP1 = N3.frac (30345941821601976241) (5509824460124432994225) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30345941821601976241 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 1 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP0 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30345941821601976241 : Int) * 5509824460124432994225 = (30345941821601976241 : Int) * 5509824460124432994225 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP0 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 0 q11EdgeS003G007082P05LogP0 q11EdgeS003G007082P05LogP1 q11EdgeS003G007082P05LogP0_exact hBridge19
theorem q11EdgeS003G007082P05LogP2_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P05LogP2 := by
  have hBridge1 : q11EdgeS003G007082P05LogP2 = N3.frac (920876185040051868015382925116728490081) (30358165581385499510439371057051798883350625) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP1 = N3.frac (30345941821601976241) (5509824460124432994225) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30358165581385499510439371057051798883350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30345941821601976241 : Int) * (30345941821601976241 : Int) * (30358165581385499510439371057051798883350625 : Int) = (920876185040051868015382925116728490081 : Int) * 5509824460124432994225 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP1 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (920876185040051868015382925116728490081) (30358165581385499510439371057051798883350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30358165581385499510439371057051798883350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30358165581385499510439371057051798883350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (920876185040051868015382925116728490081 : Int) * 30358165581385499510439371057051798883350625 = (920876185040051868015382925116728490081 : Int) * 30358165581385499510439371057051798883350625 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP1 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 1 q11EdgeS003G007082P05LogP1 q11EdgeS003G007082P05LogP2 q11EdgeS003G007082P05LogP1_exact hBridge19
theorem q11EdgeS003G007082P05LogP3_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P05LogP3 := by
  have hBridge1 : q11EdgeS003G007082P05LogP3 = N3.frac (27944855136124190125914011836581970737288554280177566165521) (167268163284825503334407007625241299560440719017265329769275140625) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP2 = N3.frac (920876185040051868015382925116728490081) (30358165581385499510439371057051798883350625) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (30358165581385499510439371057051798883350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167268163284825503334407007625241299560440719017265329769275140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920876185040051868015382925116728490081 : Int) * (30345941821601976241 : Int) * (167268163284825503334407007625241299560440719017265329769275140625 : Int) = (27944855136124190125914011836581970737288554280177566165521 : Int) * 30358165581385499510439371057051798883350625 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP2 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (27944855136124190125914011836581970737288554280177566165521) (167268163284825503334407007625241299560440719017265329769275140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167268163284825503334407007625241299560440719017265329769275140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167268163284825503334407007625241299560440719017265329769275140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27944855136124190125914011836581970737288554280177566165521 : Int) * 167268163284825503334407007625241299560440719017265329769275140625 = (27944855136124190125914011836581970737288554280177566165521 : Int) * 167268163284825503334407007625241299560440719017265329769275140625 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP2 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 2 q11EdgeS003G007082P05LogP2 q11EdgeS003G007082P05LogP3 q11EdgeS003G007082P05LogP2_exact hBridge19
theorem q11EdgeS003G007082P05LogP4_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P05LogP4 := by
  have hBridge1 : q11EdgeS003G007082P05LogP4 = N3.frac (848012948173919847841862850922788877025898064508273918846184074246590115386561) (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP3 = N3.frac (27944855136124190125914011836581970737288554280177566165521) (167268163284825503334407007625241299560440719017265329769275140625) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (167268163284825503334407007625241299560440719017265329769275140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27944855136124190125914011836581970737288554280177566165521 : Int) * (30345941821601976241 : Int) * (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 : Int) = (848012948173919847841862850922788877025898064508273918846184074246590115386561 : Int) * 167268163284825503334407007625241299560440719017265329769275140625 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP3 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (848012948173919847841862850922788877025898064508273918846184074246590115386561) (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (848012948173919847841862850922788877025898064508273918846184074246590115386561 : Int) * 921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 = (848012948173919847841862850922788877025898064508273918846184074246590115386561 : Int) * 921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP3 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 3 q11EdgeS003G007082P05LogP3 q11EdgeS003G007082P05LogP4 q11EdgeS003G007082P05LogP3_exact hBridge19
theorem q11EdgeS003G007082P05LogP5_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P05LogP5 := by
  have hBridge1 : q11EdgeS003G007082P05LogP5 = N3.frac (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201) (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP4 = N3.frac (848012948173919847841862850922788877025898064508273918846184074246590115386561) (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (848012948173919847841862850922788877025898064508273918846184074246590115386561 : Int) * (30345941821601976241 : Int) * (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 : Int) = (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201 : Int) * 921618217466819183499774339095504011143934703613751491300648550740037621655826687890625 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP4 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201) (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201 : Int) * 5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 = (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201 : Int) * 5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP4 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 4 q11EdgeS003G007082P05LogP4 q11EdgeS003G007082P05LogP5 q11EdgeS003G007082P05LogP4_exact hBridge19
theorem q11EdgeS003G007082P05LogP6_exact : (q11EdgeS003G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P05LogP6 := by
  have hBridge1 : q11EdgeS003G007082P05LogP6 = N3.frac (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441) (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625) := rfl
  have hBridge2 : q11EdgeS003G007082P05LogP5 = N3.frac (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201) (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625) := rfl
  have hBridge3 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hInt4 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge8 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge10 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge9.trans hBridge8
  have hInt11 : (5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25733751589250943538987406566603283986729870005273246690959843612009132995363284255995739252697201 : Int) * (30345941821601976241 : Int) * (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 : Int) = (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441 : Int) * 5077954597494959289975988563618288912254438052956035921748337624678609127972489307312333646879395018056640625 * 5509824460124432994225 := rfl
  have hBridge15 : (q11EdgeS003G007082P05LogP5 * (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441) (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441 : Int) * 27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 = (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441 : Int) * 27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 := rfl
  have hBridge19 : (q11EdgeS003G007082P05LogP5 * (q11EdgeS003G007082P05LogY ^ 2)) = q11EdgeS003G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05LogY ^ 2) 5 q11EdgeS003G007082P05LogP5 q11EdgeS003G007082P05LogP6 q11EdgeS003G007082P05LogP5_exact hBridge19
def q11EdgeS003G007082P05LogPositive : QI := ⟨((925620640797 : Rat) / 1099511627776), ((925620640799 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P05LogPositive_exact : logPos q11EdgeS003G007082P05LogArgument q11EdgeS003G007082P05LogK = q11EdgeS003G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P05LogArgument q11EdgeS003G007082P05LogK q11EdgeS003G007082P05LogDown q11EdgeS003G007082P05LogUp q11EdgeS003G007082P05LogY q11EdgeS003G007082P05LogH0 q11EdgeS003G007082P05LogP6 q11EdgeS003G007082P05LogPositive
    q11EdgeS003G007082P05LogDown_exact q11EdgeS003G007082P05LogUp_exact q11EdgeS003G007082P05LogY_exact q11EdgeS003G007082P05LogH0_exact q11EdgeS003G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05LogDown = N3.frac (39868453447) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G007082P05LogUp = N3.frac (1275790510305) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P05LogY = N3.frac (5508715079) (74228191815) := rfl
  have hBridge7 : q11EdgeS003G007082P05LogH0 = N3.frac (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164) (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875) := rfl
  have hBridge8 : q11EdgeS003G007082P05LogP6 = N3.frac (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441) (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (39868453447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39868453446 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (74228191815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74228191814 rfl
  have hInt15 : (0 : Int) * 74228191815 ≤ (5508715079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5508715079 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G007082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5508715079 : Int) * (6217820868681362428375325053557133006332652862418274128820383205316370585340898605728356710692018150586224164 : Int) * (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) = (34252203577825900055455210594056661179993287313276059098588433445684643609019464504785874390079960911076025741900968956 : Int) * 74228191815 * 6206388952493839132192874911089019781644313175835155015470190430162744489744153597826185568408149466513671875 := rfl
  have hBridge21 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0) = N3.frac (34252203577825900055455210594056661179993287313276059098588433445684643609019464504785874390079960911076025741900968956) (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (34252203577825900055455210594056661179993287313276059098588433445684643609019464504785874390079960911076025741900968956 : Int) * (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) = (68504407155651800110910421188113322359986574626552118197176866891369287218038929009571748780159921822152051483801937912 : Int) * 1 * 460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) = N3.frac (68504407155651800110910421188113322359986574626552118197176866891369287218038929009571748780159921822152051483801937912) (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2076803741491082298288541634218770454558474624165595844104188543007348928827717304564046250382271404565117856748754556162641318273685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5508715079 : Int) * (780914928578966528651992743919119493400148132255502048319841220118177342137450807130149834072074075702897831169201441 : Int) * (2076803741491082298288541634218770454558474624165595844104188543007348928827717304564046250382271404565117856748754556162641318273685302734375 : Int) = (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 74228191815 * 27978638448679046517718837069300506637411677117054880048261735270822303659637075379619985835192763203444037130608023233613525390625 := rfl
  have hBridge31 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) = N3.frac (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839) (2076803741491082298288541634218770454558474624165595844104188543007348928827717304564046250382271404565117856748754556162641318273685302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (74228191815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5508715079 : Int) * (5508715079 : Int) * (5509824460124432994225 : Int) = (30345941821601976241 : Int) * 74228191815 * 74228191815 := rfl
  have hBridge36 : (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) = N3.frac (30345941821601976241) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G007082P05LogY ^ 2) = (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogY) := pow_two q11EdgeS003G007082P05LogY
  have hBridge38 : (q11EdgeS003G007082P05LogY ^ 2) = N3.frac (30345941821601976241) (5509824460124432994225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5509824460124432994225 - (30345941821601976241 : Int) * 1) * (5509824460124432994225 : Int) = (5479478518302831017984 : Int) * 1 * 5509824460124432994225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2)) = N3.frac (5479478518302831017984) (5509824460124432994225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2076803741491082298288541634218770454558474624165595844104188543007348928827717304564046250382271404565117856748754556162641318273685302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5509824460124432994225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2065365524907182200283303941104165897421741034566634803749374200095269253730663227108737453711904054682859581470862995264340859289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5479478518302831017984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 5509824460124432994225 * (2065365524907182200283303941104165897421741034566634803749374200095269253730663227108737453711904054682859581470862995264340859289600000000000 : Int) = (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 2076803741491082298288541634218770454558474624165595844104188543007348928827717304564046250382271404565117856748754556162641318273685302734375 * (5479478518302831017984 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))) = N3.frac (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839) (2065365524907182200283303941104165897421741034566634803749374200095269253730663227108737453711904054682859581470862995264340859289600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2065365524907182200283303941104165897421741034566634803749374200095269253730663227108737453711904054682859581470862995264340859289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * (1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 : Int) = (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 1 * 2065365524907182200283303941104165897421741034566634803749374200095269253730663227108737453711904054682859581470862995264340859289600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2)))) = N3.frac (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839) (1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275790510305 : Int) * 34359738368 - (39868453447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275790510304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (39868453447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1275790510304 : Int) = (1 : Int) * 1099511627776 * (39868453447 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) / q11EdgeS003G007082P05LogDown) = N3.frac (1) (1275790510304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((68504407155651800110910421188113322359986574626552118197176866891369287218038929009571748780159921822152051483801937912 : Int) * 1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 - (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125) * (11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000 : Int) = (1689157923383044191363683264230981495287947179493298136365050833079129802727828283365586883382228785715939044916023150737341578384390477825107 : Int) * 460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 * 1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) = N3.frac (1689157923383044191363683264230981495287947179493298136365050833079129802727828283365586883382228785715939044916023150737341578384390477825107) (11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1689157923383044191363683264230981495287947179493298136365050833079129802727828283365586883382228785715939044916023150737341578384390477825107 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000) * (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Int) = (93388383990881160362610016922310121304166694406459350584482497802322733670790985160508182643053690296669845103619932958156968203535882138839804877499 : Int) * 11359510386989502101558171676072912435819575690116491420621558100523980895518647749098055995415472300755727698089746473953874726092800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogK : Rat) * L2.lo)) = N3.frac (93388383990881160362610016922310121304166694406459350584482497802322733670790985160508182643053690296669845103619932958156968203535882138839804877499) (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((68504407155651800110910421188113322359986574626552118197176866891369287218038929009571748780159921822152051483801937912 : Int) * 1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 + (4301837842479160958621517971825839109696236996989570414294895944150761686628717351858577106482182433629540806558176178425228839 : Int) * 460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125) * (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) = (337831584676627766359243561154414233736665469590742290715796920725648858087719920024538543032793934882456330585912600127017171652063166571913 : Int) * 460689029644209613710165860476616830892223494519823709308580587664697559651563333534264469401584922809566755257470703125 * 1032682762453591100141651970552082948710870517283317401874687100047634626865331613554368726855952027341429790735431497632170429644800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) = N3.frac (337831584676627766359243561154414233736665469590742290715796920725648858087719920024538543032793934882456330585912600127017171652063166571913) (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275790510304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((337831584676627766359243561154414233736665469590742290715796920725648858087719920024538543032793934882456330585912600127017171652063166571913 : Int) * 1275790510304 + (1 : Int) * 2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000) * (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) = (337831584678408546243596630480402793770799961026007026884513850975298046044300223353729569338316100274801470526542996411800877108703166571913 : Int) * 2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 * 1275790510304 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) / q11EdgeS003G007082P05LogDown)) = N3.frac (337831584678408546243596630480402793770799961026007026884513850975298046044300223353729569338316100274801470526542996411800877108703166571913) (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((337831584678408546243596630480402793770799961026007026884513850975298046044300223353729569338316100274801470526542996411800877108703166571913 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000) * (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Int) = (93388383990969036728485596986353304660295706098967259866644001684036375457063391327535379363804377439317954124245980845094649208000873364507889591621 : Int) * 2271902077397900420311634335214582487163915138023298284124311620104796179103729549819611199083094460151145539617949294790774945218560000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) / q11EdgeS003G007082P05LogDown)) + ((q11EdgeS003G007082P05LogK : Rat) * L2.hi)) = N3.frac (93388383990969036728485596986353304660295706098967259866644001684036375457063391327535379363804377439317954124245980845094649208000873364507889591621) (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (925620640797 : Int) * 110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 ≤ (93388383990881160362610016922310121304166694406459350584482497802322733670790985160508182643053690296669845103619932958156968203535882138839804877499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60833116995371530359209536113930110100353945417478975374628193395927658837400524705524117827107084963520993694635625653605295315838292961149765812224 rfl
  have hInt114 : (93388383990881160362610016922310121304166694406459350584482497802322733670790985160508182643053690296669845103619932958156968203535882138839804877499 : Int) * 1099511627776 < ((925620640797 : Int)+1) * 110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50099601627572826101319484160219425405696598431314886154879209929501842095398769719261585253122136723546659607022054756100512556161707038850234187775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogK : Rat) * L2.lo))) = N3.frac (925620640797) 1099511627776 := root129_rdn_cert (925620640797 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((925620640799 : Int)-1) * 110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 < (93388383990969036728485596986353304660295706098967259866644001684036375457063391327535379363804377439317954124245980845094649208000873364507889591621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46521484459325549603015375694020926881811520152619926552229630799843753964895235575495751630414523713308411145552794333836713983711470077693600464895 rfl
  have hInt118 : (93388383990969036728485596986353304660295706098967259866644001684036375457063391327535379363804377439317954124245980845094649208000873364507889591621 : Int) * 1099511627776 ≤ (925620640799 : Int) * 110932718622944356460529020274149535506050543848793861529507403325429500932799294424785703080229221687067653301657680409705807872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64411234163618806857513644580128608624239023696173934977277772525585746967904058849289951449814697973759242156104886075869093888288529922306399535104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) / q11EdgeS003G007082P05LogDown)) + ((q11EdgeS003G007082P05LogK : Rat) * L2.hi))) = N3.frac (925620640799) 1099511627776 := root129_rup_cert (925620640799 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G007082P05LogPositive.lo = N3.frac (925620640797) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G007082P05LogPositive.hi = N3.frac (925620640799) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (925620640797 : Int) * 1099511627776 = (925620640797 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogK : Rat) * L2.lo))) = q11EdgeS003G007082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (925620640799 : Int) * 1099511627776 = (925620640799 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G007082P05LogY * q11EdgeS003G007082P05LogP6) / ((1 : Rat) - (q11EdgeS003G007082P05LogY ^ 2))))) + ((q11EdgeS003G007082P05LogUp - q11EdgeS003G007082P05LogDown) / q11EdgeS003G007082P05LogDown)) + ((q11EdgeS003G007082P05LogK : Rat) * L2.hi))) = q11EdgeS003G007082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G007082P05LogValue : QI := ⟨((925620640797 : Rat) / 1099511627776), ((925620640799 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P05LogValue_exact : logI q11EdgeS003G007082P05LogArgument = q11EdgeS003G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P05LogArgument q11EdgeS003G007082P05LogK q11EdgeS003G007082P05LogPositive q11EdgeS003G007082P05LogValue q11EdgeS003G007082P05LogK_exact q11EdgeS003G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05LogArgument = N3.frac (14784589111838803298595960938041788792264889) (6370884368967441550741825827273835506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6370884368967441550741825827273835506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6370884368967441550741825827273835506249999 rfl
  have hInt7 : (0 : Int) * 6370884368967441550741825827273835506250000 < (14784589111838803298595960938041788792264889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14784589111838803298595960938041788792264888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P05LogPositive.lo = N3.frac (925620640797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082P05LogPositive.hi = N3.frac (925620640799) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082P05LogValue.lo = N3.frac (925620640797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082P05LogValue.hi = N3.frac (925620640799) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (925620640797 : Int) * 1099511627776 = (925620640797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082P05LogPositive.lo = q11EdgeS003G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (925620640799 : Int) * 1099511627776 = (925620640799 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082P05LogPositive.hi = q11EdgeS003G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P05AtanMagnitude : Rat := ((3803832574001622269333 : Rat) / 561646562175000000000)
def q11EdgeS003G007082P05AtanReduced : Rat := ((561646562175000000000 : Rat) / 3803832574001622269333)
def q11EdgeS003G007082P05AtanRatio : Rat := ((-1557246325301622269333 : Rat) / 15776976858181489077332)
def q11EdgeS003G007082P05AtanDown : Rat := ((-108525889173 : Rat) / 1099511627776)
def q11EdgeS003G007082P05AtanUp : Rat := ((-27131472293 : Rat) / 274877906944)
def q11EdgeS003G007082P05AtanIndex : Nat := 1
theorem q11EdgeS003G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P05AtanArgument = q11EdgeS003G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P05AtanArgument = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt5 : (0 : Int) * 561646562175000000000 ≤ (3803832574001622269333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3803832574001622269333 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P05AtanMagnitude = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hInt8 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3803832574001622269333 : Int) * 561646562175000000000 = (3803832574001622269333 : Int) * 561646562175000000000 := rfl
  have hBridge11 : q11EdgeS003G007082P05AtanArgument = q11EdgeS003G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P05AtanMagnitude = q11EdgeS003G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P05AtanMagnitude = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt5 : (1 : Int) * 561646562175000000000 < (3803832574001622269333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242186011826622269332 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (561646562175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 561646562175000000000 * (3803832574001622269333 : Int) = (561646562175000000000 : Int) * 1 * (3803832574001622269333 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P05AtanMagnitude) = N3.frac (561646562175000000000) (3803832574001622269333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P05AtanReduced = N3.frac (561646562175000000000) (3803832574001622269333) := rfl
  have hInt14 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (561646562175000000000 : Int) * 3803832574001622269333 = (561646562175000000000 : Int) * 3803832574001622269333 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P05AtanMagnitude) = q11EdgeS003G007082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P05AtanIndex_exact : atIdx q11EdgeS003G007082P05AtanReduced = q11EdgeS003G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P05AtanReduced = N3.frac (561646562175000000000) (3803832574001622269333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3803832574001622269333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3803832574001622269332 rfl
  have hInt12 : (1 : Int) * 3803832574001622269333 ≤ (561646562175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 689339923398377730667 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3803832574001622269333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3803832574001622269332 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (561646562175000000000 : Int) * 8 < (3 : Int) * 3803832574001622269333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6918325224604866807998 rfl
  have hBridge25 : q11EdgeS003G007082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P05AtanIndex]
theorem q11EdgeS003G007082P05AtanRatio_exact : (q11EdgeS003G007082P05AtanReduced - (q11EdgeS003G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P05AtanReduced * ((q11EdgeS003G007082P05AtanIndex : Rat) / 4)) = q11EdgeS003G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P05AtanReduced = N3.frac (561646562175000000000) (3803832574001622269333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15215330296006489077332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((561646562175000000000 : Int) * 4 - (1 : Int) * 3803832574001622269333) * (15215330296006489077332 : Int) = (-1557246325301622269333 : Int) * 3803832574001622269333 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P05AtanReduced - ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1557246325301622269333) (15215330296006489077332) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (561646562175000000000 : Int) * (1 : Int) * (3803832574001622269333 : Int) = (140411640543750000000 : Int) * 3803832574001622269333 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P05AtanReduced * ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (140411640543750000000) (3803832574001622269333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3803832574001622269333 + (140411640543750000000 : Int) * 1) * (3803832574001622269333 : Int) = (3944244214545372269333 : Int) * 1 * 3803832574001622269333 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P05AtanReduced * ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3944244214545372269333) (3803832574001622269333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15215330296006489077332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3803832574001622269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15776976858181489077332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3944244214545372269333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1557246325301622269333 : Int) * 3803832574001622269333 * (15776976858181489077332 : Int) = (-1557246325301622269333 : Int) * 15215330296006489077332 * (3944244214545372269333 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P05AtanReduced - ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P05AtanReduced * ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1557246325301622269333) (15776976858181489077332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P05AtanRatio = N3.frac (-1557246325301622269333) (15776976858181489077332) := rfl
  have hInt35 : (15776976858181489077332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15776976858181489077332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1557246325301622269333 : Int) * 15776976858181489077332 = (-1557246325301622269333 : Int) * 15776976858181489077332 := rfl
  have hBridge38 : ((q11EdgeS003G007082P05AtanReduced - ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P05AtanReduced * ((q11EdgeS003G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P05AtanDown_exact : rdn q11EdgeS003G007082P05AtanRatio = q11EdgeS003G007082P05AtanDown := by
  have hBridge1 : q11EdgeS003G007082P05AtanRatio = N3.frac (-1557246325301622269333) (15776976858181489077332) := rfl
  have hInt2 : 0 < (15776976858181489077332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108525889173 : Int) * 15776976858181489077332 ≤ (-1557246325301622269333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15408906398824742733028 rfl
  have hInt4 : (-1557246325301622269333 : Int) * 1099511627776 < ((-108525889173 : Int)+1) * 15776976858181489077332 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368070459356746344303 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P05AtanRatio) = N3.frac (-108525889173) 1099511627776 := root129_rdn_cert (-108525889173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108525889173 : Int) * 1099511627776 = (-108525889173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P05AtanRatio) = q11EdgeS003G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P05AtanUp_exact : rup q11EdgeS003G007082P05AtanRatio = q11EdgeS003G007082P05AtanUp := by
  have hBridge1 : q11EdgeS003G007082P05AtanRatio = N3.frac (-1557246325301622269333) (15776976858181489077332) := rfl
  have hInt2 : 0 < (15776976858181489077332 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108525889172 : Int)-1) * 15776976858181489077332 < (-1557246325301622269333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15408906398824742733027 rfl
  have hInt4 : (-1557246325301622269333 : Int) * 1099511627776 ≤ (-108525889172 : Int) * 15776976858181489077332 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368070459356746344304 rfl
  have hBridge5 : (rup q11EdgeS003G007082P05AtanRatio) = N3.frac (-108525889172) 1099511627776 := root129_rup_cert (-108525889172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P05AtanUp = N3.frac (-27131472293) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108525889172 : Int) * 274877906944 = (-27131472293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P05AtanRatio) = q11EdgeS003G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P05AtanH0 : Rat := ((990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G007082P05AtanH1 : Rat := ((817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G007082P05AtanH2 : Rat := ((135107605053089278205023803837933403714646013563081119349690379703770565157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G007082P05AtanH3 : Rat := ((15955670165783663624831657433187111443893306442711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G007082P05AtanH4 : Rat := ((13192183198173808414152575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P05AtanP1 : Rat := ((11777868620790278623929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P05AtanP2 : Rat := ((138718189248596300012284840719399113811397041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P05AtanP3 : Rat := ((1633804608283889760676098526479258357533975485633366331998542394089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P05AtanP4 : Rat := ((19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P05AtanP5 : Rat := ((226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P05AtanP6 : Rat := ((2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P05AtanH6_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 6 0 = q11EdgeS003G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P05AtanH5_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 5 1 = q11EdgeS003G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11777868620790278623929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH6)) = q11EdgeS003G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 5 0 q11EdgeS003G007082P05AtanH6 q11EdgeS003G007082P05AtanH5 q11EdgeS003G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d58f6ca69062c19b : q11EdgeS003G007082P05AtanH4 = N3.frac (13192183198173808414152575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanH4_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 4 2 = q11EdgeS003G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH4 = N3.frac (13192183198173808414152575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d58f6ca69062c19b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11777868620790278623929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11777868620790278623929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH5) = N3.frac (-11777868620790278623929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11777868620790278623929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192183198173808414152575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH5)) = N3.frac (13192183198173808414152575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192183198173808414152575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192183198173808414152575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH5)) = q11EdgeS003G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 4 1 q11EdgeS003G007082P05AtanH5 q11EdgeS003G007082P05AtanH4 q11EdgeS003G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e15628229cb87e17 : q11EdgeS003G007082P05AtanH3 = N3.frac (15955670165783663624831657433187111443893306442711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanH3_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 3 3 = q11EdgeS003G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH3 = N3.frac (15955670165783663624831657433187111443893306442711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e15628229cb87e17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH4 = N3.frac (13192183198173808414152575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d58f6ca69062c19b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11777868620790278623929 : Int) * (13192183198173808414152575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17263977836609782201267960956000253188850218575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH4) = N3.frac (-17263977836609782201267960956000253188850218575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17263977836609782201267960956000253188850218575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15955670165783663624831657433187111443893306442711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH4)) = N3.frac (15955670165783663624831657433187111443893306442711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15955670165783663624831657433187111443893306442711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15955670165783663624831657433187111443893306442711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH4)) = q11EdgeS003G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 3 2 q11EdgeS003G007082P05AtanH4 q11EdgeS003G007082P05AtanH3 q11EdgeS003G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54bfa794ae4ca425 : q11EdgeS003G007082P05AtanH2 = N3.frac (135107605053089278205023803837933403714646013563081119349690379703770565157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanH2_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 2 4 = q11EdgeS003G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH2 = N3.frac (135107605053089278205023803837933403714646013563081119349690379703770565157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54bfa794ae4ca425
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH3 = N3.frac (15955670165783663624831657433187111443893306442711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e15628229cb87e17
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11777868620790278623929 : Int) * (15955670165783663624831657433187111443893306442711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-187923786969263034578020743854264400814049299268308085134659559152231519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH3) = N3.frac (-187923786969263034578020743854264400814049299268308085134659559152231519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-187923786969263034578020743854264400814049299268308085134659559152231519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135107605053089278205023803837933403714646013563081119349690379703770565157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH3)) = N3.frac (135107605053089278205023803837933403714646013563081119349690379703770565157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135107605053089278205023803837933403714646013563081119349690379703770565157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135107605053089278205023803837933403714646013563081119349690379703770565157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH3)) = q11EdgeS003G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 2 3 q11EdgeS003G007082P05AtanH3 q11EdgeS003G007082P05AtanH2 q11EdgeS003G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_89c123dc1ce29764 : q11EdgeS003G007082P05AtanH1 = N3.frac (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanH1_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 1 5 = q11EdgeS003G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH1 = N3.frac (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89c123dc1ce29764
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH2 = N3.frac (135107605053089278205023803837933403714646013563081119349690379703770565157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54bfa794ae4ca425
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11777868620790278623929 : Int) * (135107605053089278205023803837933403714646013563081119349690379703770565157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1591279621984906296033097987346081464092251956771461174685170347065998563666800986225008593841853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH2) = N3.frac (-1591279621984906296033097987346081464092251956771461174685170347065998563666800986225008593841853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1591279621984906296033097987346081464092251956771461174685170347065998563666800986225008593841853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH2)) = N3.frac (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH2)) = q11EdgeS003G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 1 4 q11EdgeS003G007082P05AtanH2 q11EdgeS003G007082P05AtanH1 q11EdgeS003G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d850bf6d9b343901 : q11EdgeS003G007082P05AtanH0 = N3.frac (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanH0_exact : hsum (-q11EdgeS003G007082P05AtanDown ^ 2) 0 6 = q11EdgeS003G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge8 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (-11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P05AtanH0 = N3.frac (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d850bf6d9b343901
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P05AtanH1 = N3.frac (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_89c123dc1ce29764
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11777868620790278623929 : Int) * (817581169963595662833984062913239319729764485236996932905555507970356598734546208800165377689056201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3209787868887745607203191137205113580003710447725057925546978870856406273667894502379599217779747250667349504189674811243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH1) = N3.frac (-3209787868887745607203191137205113580003710447725057925546978870856406273667894502379599217779747250667349504189674811243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3209787868887745607203191137205113580003710447725057925546978870856406273667894502379599217779747250667349504189674811243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH1)) = N3.frac (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P05AtanDown ^ 2)) * q11EdgeS003G007082P05AtanH1)) = q11EdgeS003G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P05AtanDown ^ 2) 0 5 q11EdgeS003G007082P05AtanH1 q11EdgeS003G007082P05AtanH0 q11EdgeS003G007082P05AtanH1_exact hBridge33
theorem q11EdgeS003G007082P05AtanP0_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65441037faaea2d5 : q11EdgeS003G007082P05AtanP1 = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP1_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP1 = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65441037faaea2d5
  have hBridge2 : q11EdgeS003G007082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP0 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11777868620790278623929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11777868620790278623929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP0 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 0 q11EdgeS003G007082P05AtanP0 q11EdgeS003G007082P05AtanP1 q11EdgeS003G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48aec7ba518180d0 : q11EdgeS003G007082P05AtanP2 = N3.frac (138718189248596300012284840719399113811397041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP2_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP2 = N3.frac (138718189248596300012284840719399113811397041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48aec7ba518180d0
  have hBridge2 : q11EdgeS003G007082P05AtanP1 = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65441037faaea2d5
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11777868620790278623929 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (138718189248596300012284840719399113811397041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP1 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (138718189248596300012284840719399113811397041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138718189248596300012284840719399113811397041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (138718189248596300012284840719399113811397041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP1 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 1 q11EdgeS003G007082P05AtanP1 q11EdgeS003G007082P05AtanP2 q11EdgeS003G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fa9271252ed73efa : q11EdgeS003G007082P05AtanP3 = N3.frac (1633804608283889760676098526479258357533975485633366331998542394089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP3_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP3 = N3.frac (1633804608283889760676098526479258357533975485633366331998542394089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa9271252ed73efa
  have hBridge2 : q11EdgeS003G007082P05AtanP2 = N3.frac (138718189248596300012284840719399113811397041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48aec7ba518180d0
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138718189248596300012284840719399113811397041 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1633804608283889760676098526479258357533975485633366331998542394089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP2 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (1633804608283889760676098526479258357533975485633366331998542394089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1633804608283889760676098526479258357533975485633366331998542394089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1633804608283889760676098526479258357533975485633366331998542394089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP2 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 2 q11EdgeS003G007082P05AtanP2 q11EdgeS003G007082P05AtanP3 q11EdgeS003G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e747a99626cfa2d8 : q11EdgeS003G007082P05AtanP4 = N3.frac (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP4_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP4 = N3.frac (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e747a99626cfa2d8
  have hBridge2 : q11EdgeS003G007082P05AtanP3 = N3.frac (1633804608283889760676098526479258357533975485633366331998542394089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fa9271252ed73efa
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1633804608283889760676098526479258357533975485633366331998542394089 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP3 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP3 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 3 q11EdgeS003G007082P05AtanP3 q11EdgeS003G007082P05AtanP4 q11EdgeS003G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c7c4cdc20780377 : q11EdgeS003G007082P05AtanP5 = N3.frac (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP5_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP5 = N3.frac (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c7c4cdc20780377
  have hBridge2 : q11EdgeS003G007082P05AtanP4 = N3.frac (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e747a99626cfa2d8
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19242736028409378121409782093294936370258603320042908983261290602940272830814424143555681 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP4 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP4 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 4 q11EdgeS003G007082P05AtanP4 q11EdgeS003G007082P05AtanP5 q11EdgeS003G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_368a94f6b21b8302 : q11EdgeS003G007082P05AtanP6 = N3.frac (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanP6_exact : (q11EdgeS003G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P05AtanP6 = N3.frac (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_368a94f6b21b8302
  have hBridge2 : q11EdgeS003G007082P05AtanP5 = N3.frac (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c7c4cdc20780377
  have hBridge3 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-108525889173 : Int) * (-108525889173 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11777868620790278623929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P05AtanDown ^ 2) = (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanDown) := pow_two q11EdgeS003G007082P05AtanDown
  have hBridge10 : (q11EdgeS003G007082P05AtanDown ^ 2) = N3.frac (11777868620790278623929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226638416847153366039027176670122705166374372740392777841106240749597044340631992697866679013163957933870490649 : Int) * (11777868620790278623929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P05AtanP5 * (q11EdgeS003G007082P05AtanDown ^ 2)) = N3.frac (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P05AtanP5 * (q11EdgeS003G007082P05AtanDown ^ 2)) = q11EdgeS003G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P05AtanDown ^ 2) 5 q11EdgeS003G007082P05AtanP5 q11EdgeS003G007082P05AtanP6 q11EdgeS003G007082P05AtanP5_exact hBridge19
def q11EdgeS003G007082P05AtanSeries : QI := ⟨((-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401 : Rat) / (385 * 2 ^ 520)), ((-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G007082P05AtanShifted : QI := ⟨((18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247 : Rat) / (36716461181640625 * 2 ^ 520)), ((18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS003G007082P05AtanPositive : QI := ⟨((179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Rat) / (36716461181640625 * 2 ^ 520)), ((179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS003G007082P05AtanValue : QI := ⟨((1565927437503 : Rat) / 1099511627776), ((1565927437505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9488075f3b375bc7 : q11EdgeS003G007082P05AtanSeries.lo = N3.frac (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8791f982e9eae30 : q11EdgeS003G007082P05AtanSeries.hi = N3.frac (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanSeries_exact : atser q11EdgeS003G007082P05AtanRatio = q11EdgeS003G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P05AtanRatio q11EdgeS003G007082P05AtanDown q11EdgeS003G007082P05AtanUp q11EdgeS003G007082P05AtanH0 q11EdgeS003G007082P05AtanP6 q11EdgeS003G007082P05AtanSeries
    q11EdgeS003G007082P05AtanDown_exact q11EdgeS003G007082P05AtanUp_exact q11EdgeS003G007082P05AtanH0_exact q11EdgeS003G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05AtanDown = N3.frac (-108525889173) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P05AtanUp = N3.frac (-27131472293) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G007082P05AtanH0 = N3.frac (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d850bf6d9b343901
  have hBridge7 : q11EdgeS003G007082P05AtanP6 = N3.frac (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_368a94f6b21b8302
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-108525889173 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108525889172 rfl
  have hBridge11 : q11EdgeS003G007082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-108525889173 : Int) * (990956415194572061410325690083954458036933019791525994514256873397292928202815965430033861795073317852155371705318110138517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-107544426090679500767779155919885986578495472046719365645202847410768104324355451530774854170809325730632416268867973235602503620576441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) = N3.frac (-107544426090679500767779155919885986578495472046719365645202847410768104324355451530774854170809325730632416268867973235602503620576441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P05AtanDown) = N3.frac (108525889173) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-108525889173) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (108525889173 : Int) * (2669317498049674462393847332264377139217251147677716822900724672238083549534963875427033348024219602408757643311298947710991782139921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (289690054960888614354483031858405500546566190022578952243801714160697005166745945233152799175851595090826955842618694337954616182430827224975333 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) = N3.frac (289690054960888614354483031858405500546566190022578952243801714160697005166745945233152799175851595090826955842618694337954616182430827224975333) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (289690054960888614354483031858405500546566190022578952243801714160697005166745945233152799175851595090826955842618694337954616182430827224975333 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22283850381606816488806387066031192349735860770967611711061670320053615782057380402550215321219353468525150449432207256765739706340832863459641 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat)) = N3.frac (22283850381606816488806387066031192349735860770967611711061670320053615782057380402550215321219353468525150449432207256765739706340832863459641) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-107544426090679500767779155919885986578495472046719365645202847410768104324355451530774854170809325730632416268867973235602503620576441 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (22283850381606816488806387066031192349735860770967611711061670320053615782057380402550215321219353468525150449432207256765739706340832863459641 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) - (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat))) = N3.frac (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-107544426090679500767779155919885986578495472046719365645202847410768104324355451530774854170809325730632416268867973235602503620576441 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (22283850381606816488806387066031192349735860770967611711061670320053615782057380402550215321219353468525150449432207256765739706340832863459641 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-130013233456651046302165309551872829803654171638614331674261324781065199116720839886451698287709467708015351978945751479911366744098568438514978711801490837831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) + (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat))) = N3.frac (-130013233456651046302165309551872829803654171638614331674261324781065199116720839886451698287709467708015351978945751479911366744098568438514978711801490837831) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27131472293 : Int) * 1099511627776 - (-108525889173 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G007082P05AtanUp - q11EdgeS003G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-130013233456651046302165309551872829803654171638614331674261324781065199116720839886451698287709467708015351978945751479911366744098568438514978711801490837831 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) + (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P05AtanUp - q11EdgeS003G007082P05AtanDown)) = N3.frac (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P05AtanSeries.lo = N3.frac (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9488075f3b375bc7
  have hBridge53 : q11EdgeS003G007082P05AtanSeries.hi = N3.frac (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8791f982e9eae30
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) - (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat))) = q11EdgeS003G007082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P05AtanDown * q11EdgeS003G007082P05AtanH0) + (((-q11EdgeS003G007082P05AtanDown) * q11EdgeS003G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P05AtanUp - q11EdgeS003G007082P05AtanDown)) = q11EdgeS003G007082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_761c3bc325c2cb55 : q11EdgeS003G007082P05AtanShifted.lo = N3.frac (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f283407bb659a20 : q11EdgeS003G007082P05AtanShifted.hi = N3.frac (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanShifted_exact : atanS q11EdgeS003G007082P05AtanReduced = q11EdgeS003G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P05AtanReduced q11EdgeS003G007082P05AtanRatio q11EdgeS003G007082P05AtanIndex q11EdgeS003G007082P05AtanSeries q11EdgeS003G007082P05AtanShifted
    q11EdgeS003G007082P05AtanIndex_exact q11EdgeS003G007082P05AtanRatio_exact q11EdgeS003G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P05AtanSeries.lo = N3.frac (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9488075f3b375bc7
  have hBridge9 : q11EdgeS003G007082P05AtanSeries.hi = N3.frac (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8791f982e9eae30
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-130013233456668204866959146800569210721695015656723628287054969842082716602867281170603882470619431373812690881116515845757429543686278058088861153106354761401 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P05AtanSeries.lo) = N3.frac (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (-130013233455449173110293652542790914870183802610901121389335310887984423687265071767006088523963149858335907570049218111429625194283820967878452721958569120071 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P05AtanSeries.hi) = N3.frac (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P05AtanShifted.lo = N3.frac (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_761c3bc325c2cb55
  have hBridge21 : q11EdgeS003G007082P05AtanShifted.hi = N3.frac (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f283407bb659a20
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P05AtanSeries.lo) = q11EdgeS003G007082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P05AtanSeries.hi) = q11EdgeS003G007082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ac2c31f0ae078d58 : q11EdgeS003G007082P05AtanPositive.lo = N3.frac (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4b50be74fac861e : q11EdgeS003G007082P05AtanPositive.hi = N3.frac (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P05AtanPositive_exact : atanP q11EdgeS003G007082P05AtanMagnitude = q11EdgeS003G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P05AtanMagnitude q11EdgeS003G007082P05AtanReduced q11EdgeS003G007082P05AtanShifted q11EdgeS003G007082P05AtanPositive
    q11EdgeS003G007082P05AtanReduced_exact q11EdgeS003G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05AtanMagnitude = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt7 : (1 : Int) * 561646562175000000000 < (3803832574001622269333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3242186011826622269332 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P05AtanShifted.lo = N3.frac (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_761c3bc325c2cb55
  have hBridge24 : q11EdgeS003G007082P05AtanShifted.hi = N3.frac (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f283407bb659a20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18474539764116387070651301216051767774955177933346250493190607007229930656325504529820582409942140645345286574963720858264947218363473480052324021637576369450161712849049449 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P05AtanShifted.hi) = N3.frac (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (18474539764000131142677702606420364749158359690942376736174578455684457033219589666674350942479183349398786867482149876476878119958762975467563317928195595028675716517636247 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P05AtanShifted.lo) = N3.frac (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P05AtanPositive.lo = N3.frac (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac2c31f0ae078d58
  have hBridge46 : q11EdgeS003G007082P05AtanPositive.hi = N3.frac (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4b50be74fac861e
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P05AtanShifted.hi) = q11EdgeS003G007082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P05AtanShifted.lo) = q11EdgeS003G007082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P05AtanValue_exact : atanI q11EdgeS003G007082P05AtanArgument = q11EdgeS003G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P05AtanArgument q11EdgeS003G007082P05AtanMagnitude q11EdgeS003G007082P05AtanPositive q11EdgeS003G007082P05AtanValue
    q11EdgeS003G007082P05AtanMagnitude_exact q11EdgeS003G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05AtanArgument = N3.frac (3803832574001622269333) (561646562175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (561646562175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561646562174999999999 rfl
  have hInt7 : (0 : Int) * 561646562175000000000 ≤ (3803832574001622269333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3803832574001622269333 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P05AtanPositive.lo = N3.frac (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac2c31f0ae078d58
  have hBridge10 : q11EdgeS003G007082P05AtanPositive.hi = N3.frac (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4b50be74fac861e
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1565927437503 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118593664211269041546837023650624652603442127797844885783741949708979983173721564789651878180431074026451668289254465733590569932590249592101304641719735494640659804828205056 rfl
  have hInt13 : (179485913043238287544502276799891808779997239279747138890465652195100130490552287372817075262706469196421182023308527811907952059070134172999844969632636828357401703665019031 : Int) * 1099511627776 < ((1565927437503 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7431874192732420448670779677237914756898590974813108611364767962721167987858405573354020374116236023857469049656597000264294444426338040451843670471240505359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P05AtanPositive.lo) = N3.frac (1565927437503) 1099511627776 := root129_rdn_cert (1565927437503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1565927437505 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120392871104961124339255795536136360573837197075822500839785617360851966225949815360324469103927289618711678658917528680225895126584287231034775006803603367635189131995250687 rfl
  have hInt17 : (179485913043354543473106003101543219115771596538790325484283384340508894085633735824321812485977326344182711223562835343947566844169399991253879995227100540941653441557387113 : Int) * 1099511627776 ≤ (1565927437505 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5632667299040337656252007791726206786503521696835493555321100310849184935630155002681429450620020431597458679993534053628969250432300401518373305387372632364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS003G007082P05AtanPositive.hi) = N3.frac (1565927437505) 1099511627776 := root129_rup_cert (1565927437505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P05AtanValue.lo = N3.frac (1565927437503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G007082P05AtanValue.hi = N3.frac (1565927437505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565927437503 : Int) * 1099511627776 = (1565927437503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P05AtanPositive.lo) = q11EdgeS003G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565927437505 : Int) * 1099511627776 = (1565927437505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P05AtanPositive.hi) = q11EdgeS003G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P05 : EV := ⟨⟨((-611081649015 : Rat) / 1099511627776), ((-152770412253 : Rat) / 274877906944)⟩, ⟨((925620640797 : Rat) / 2199023255552), ((925620640799 : Rat) / 2199023255552)⟩, ⟨((1565927437503 : Rat) / 1099511627776), ((1565927437505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P05AtU_exact : edge q11EdgeS003G007082P05U q11EdgeS003G007082Y = q11EdgeS003G007082P05 := by
  refine q11Edge082_exact q11EdgeS003G007082P05U q11EdgeS003G007082Y q11EdgeS003G007082P05LogArgument q11EdgeS003G007082P05AtanArgument q11EdgeS003G007082P05LogValue q11EdgeS003G007082P05AtanValue q11EdgeS003G007082P05
    q11EdgeS003G007082P05LogArgument_exact q11EdgeS003G007082P05AtanArgument_exact q11EdgeS003G007082P05LogValue_exact q11EdgeS003G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P05U = N3.frac (3803832574001622269333) (2524061086615663022500) := rfl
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
  have hInt18 : (0 : Int) * 2524061086615663022500 ≤ (3803832574001622269333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3803832574001622269333 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P05LogValue.lo = N3.frac (925620640797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082P05LogValue.hi = N3.frac (925620640799) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (925620640797 : Int) * (2199023255552 : Int) = (925620640797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) = N3.frac (925620640797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (925620640799 : Int) * (2199023255552 : Int) = (925620640799 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) = N3.frac (925620640799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P05AtanValue.lo = N3.frac (1565927437503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G007082P05AtanValue.hi = N3.frac (1565927437505) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((925620640797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1273402614755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1273402614755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1110093805580338790706586845184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3803832574001622269333 : Int) * (-1273402614755 : Int) * (1110093805580338790706586845184000 : Int) = (-968762069164781566276095809961683 : Int) * 2524061086615663022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-968762069164781566276095809961683) (1110093805580338790706586845184000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (1565927437503 : Int) * (8672607856096396802395209728 : Int) = (2748430505903334738278203125 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.lo) = N3.frac (2748430505903334738278203125) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1110093805580338790706586845184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1110093805580338790706586845184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-968762069164781566276095809961683 : Int) * 8672607856096396802395209728 + (2748430505903334738278203125 : Int) * 1110093805580338790706586845184000) * (1110093805580338790706586845184000 : Int) = (-616962964409154719776485809961683 : Int) * 1110093805580338790706586845184000 * 8672607856096396802395209728 := rfl
  have hBridge57 : ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.lo)) = N3.frac (-616962964409154719776485809961683) (1110093805580338790706586845184000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((925620640799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1273402614753 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1273402614753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2524061086615663022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3803832574001622269333 : Int) * (-1273402614753 : Int) * (5550469027901693953532934225920000 : Int) = (-4843810345816300166232475805269749 : Int) * 2524061086615663022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4843810345816300166232475805269749) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (299055443313668855255007232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1565927437505 : Int) * (299055443313668855255007232 : Int) = (94773465720925690665234375 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.hi) = N3.frac (94773465720925690665234375) (299055443313668855255007232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299055443313668855255007232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5550469027901693953532934225920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4843810345816300166232475805269749 : Int) * 299055443313668855255007232 + (94773465720925690665234375 : Int) * 5550469027901693953532934225920000) * (5550469027901693953532934225920000 : Int) = (-3084814822035919347485725805269749 : Int) * 5550469027901693953532934225920000 * 299055443313668855255007232 := rfl
  have hBridge77 : ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.hi)) = N3.frac (-3084814822035919347485725805269749) (5550469027901693953532934225920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1110093805580338790706586845184000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-611081649015 : Int) * 1110093805580338790706586845184000 ≤ (-616962964409154719776485809961683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354177269674994577409359575252992 rfl
  have hInt80 : (-616962964409154719776485809961683 : Int) * 1099511627776 < ((-611081649015 : Int)+1) * 1110093805580338790706586845184000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755916535905344213297227269931007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.lo))) = N3.frac (-611081649015) 1099511627776 := root129_rdn_cert (-611081649015 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5550469027901693953532934225920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-611081649012 : Int)-1) * 5550469027901693953532934225920000 < (-3084814822035919347485725805269749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1504812286274690902710165256011775 rfl
  have hInt84 : (-3084814822035919347485725805269749 : Int) * 1099511627776 ≤ (-611081649012 : Int) * 5550469027901693953532934225920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4045656741627003050822768969908224 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.hi))) = N3.frac (-611081649012) 1099511627776 := root129_rup_cert (-611081649012 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P05.g.lo = N3.frac (-611081649015) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-611081649015 : Int) * 1099511627776 = (-611081649015 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.lo))) = q11EdgeS003G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P05.g.hi = N3.frac (-152770412253) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-611081649012 : Int) * 274877906944 = (-152770412253 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P05AtanValue.hi))) = q11EdgeS003G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P05.l.lo = N3.frac (925620640797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (925620640797 : Int) * 2199023255552 = (925620640797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.lo) = q11EdgeS003G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P05.l.hi = N3.frac (925620640799) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (925620640799 : Int) * 2199023255552 = (925620640799 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P05LogValue.hi) = q11EdgeS003G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P05.a.lo = N3.frac (1565927437503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1565927437503 : Int) * 1099511627776 = (1565927437503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G007082P05AtanValue.lo = q11EdgeS003G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P05.a.hi = N3.frac (1565927437505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1565927437505 : Int) * 1099511627776 = (1565927437505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P05AtanValue.hi = q11EdgeS003G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P05_exact : edge (q11EdgeS003G007082X - pinnedEdge 5) q11EdgeS003G007082Y = q11EdgeS003G007082P05 := by
  rw [q11EdgeS003G007082P05U_exact]
  exact q11EdgeS003G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
