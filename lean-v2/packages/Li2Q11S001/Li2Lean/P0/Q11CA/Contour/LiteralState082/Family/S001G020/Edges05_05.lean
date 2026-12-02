/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P05U : Rat := ((3822973337505961136933 : Rat) / 2505390813981700022500)
def q11EdgeS001G020082P05LogArgument : Rat := ((14685800058285050161342751582928533976646489 : Rat) / 6276983130783885404950521519176500506250000)
def q11EdgeS001G020082P05AtanArgument : Rat := ((3822973337505961136933 : Rat) / 265847548425000000000)
theorem q11EdgeS001G020082P05U_exact : q11EdgeS001G020082X - pinnedEdge 5 = q11EdgeS001G020082P05U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (28 : Int) * 5010781627963400045000) * (2505390813981700022500 : Int) = (3822973337505961136933 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 5) = N3.frac (3822973337505961136933) (2505390813981700022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P05U = N3.frac (3822973337505961136933) (2505390813981700022500) := rfl
  have hInt9 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3822973337505961136933 : Int) * 2505390813981700022500 = (3822973337505961136933 : Int) * 2505390813981700022500 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 5) = q11EdgeS001G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P05LogArgument_exact : q11EdgeS001G020082P05U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P05LogArgument := by
  have hBridge1 : q11EdgeS001G020082P05U = N3.frac (3822973337505961136933) (2505390813981700022500) := rfl
  have hInt2 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3822973337505961136933 : Int) * (3822973337505961136933 : Int) * (6276983130783885404950521519176500506250000 : Int) = (14615125139281467441362126582928533976646489 : Int) * 2505390813981700022500 * 2505390813981700022500 := rfl
  have hBridge6 : (q11EdgeS001G020082P05U * q11EdgeS001G020082P05U) = N3.frac (14615125139281467441362126582928533976646489) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05U ^ 2) = (q11EdgeS001G020082P05U * q11EdgeS001G020082P05U) := pow_two q11EdgeS001G020082P05U
  have hBridge8 : (q11EdgeS001G020082P05U ^ 2) = N3.frac (14615125139281467441362126582928533976646489) (6276983130783885404950521519176500506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14615125139281467441362126582928533976646489 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 6276983130783885404950521519176500506250000) * (6276983130783885404950521519176500506250000 : Int) = (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P05U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P05LogArgument = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := rfl
  have hInt23 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 = (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P05U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P05AtanArgument_exact : q11EdgeS001G020082P05U / q11EdgeS001G020082Y = q11EdgeS001G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P05U = N3.frac (3822973337505961136933) (2505390813981700022500) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3822973337505961136933 : Int) * 1002156325592680009 * (265847548425000000000 : Int) = (3822973337505961136933 : Int) * 2505390813981700022500 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P05U / q11EdgeS001G020082Y) = N3.frac (3822973337505961136933) (265847548425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P05AtanArgument = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hInt10 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3822973337505961136933 : Int) * 265847548425000000000 = (3822973337505961136933 : Int) * 265847548425000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P05U / q11EdgeS001G020082Y) = q11EdgeS001G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P05LogK : Int := 1
def q11EdgeS001G020082P05LogDown : Rat := ((643111809879 : Rat) / 549755813888)
def q11EdgeS001G020082P05LogUp : Rat := ((1286223619759 : Rat) / 1099511627776)
def q11EdgeS001G020082P05LogY : Rat := ((93355995991 : Rat) / 1192867623767)
theorem q11EdgeS001G020082P05LogK_exact : logRed q11EdgeS001G020082P05LogArgument = q11EdgeS001G020082P05LogK := by
  have hBridge1 : q11EdgeS001G020082P05LogArgument = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := rfl
  have hInt2 : (6276983130783885404950521519176500506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-299909172499853014198931135028198924825591 : Int) * 14685800058285050161342751582928533976646489 + (701675637995307033315146906696761621865662 : Int) * 6276983130783885404950521519176500506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P05LogArgument.num = (14685800058285050161342751582928533976646489 : Int) ∧ q11EdgeS001G020082P05LogArgument.den = (6276983130783885404950521519176500506250000 : Nat) := N3.canonical hInt2 (-299909172499853014198931135028198924825591) (701675637995307033315146906696761621865662) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14685800058285050161342751582928533976646489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14685800058285050161342751582928533976646489 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14685800058285050161342751582928533976646489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6276983130783885404950521519176500506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6276983130783885404950521519176500506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6276983130783885404950521519176500506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12553966261567770809901043038353001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14685800058285050161342751582928533976646489 : Int) * 1 * (12553966261567770809901043038353001012500000 : Int) = (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P05LogArgument / pow2z (1 : Int)) = N3.frac (14685800058285050161342751582928533976646489) (12553966261567770809901043038353001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12553966261567770809901043038353001012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12553966261567770809901043038353001012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14685800058285050161342751582928533976646489 : Int) * 3 ≤ (4 : Int) * 12553966261567770809901043038353001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6158464871415932755575917404626402120060533 rfl
  have hBridge42 : (q11EdgeS001G020082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12553966261567770809901043038353001012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12553966261567770809901043038353001012499999 rfl
  have hInt45 : (2 : Int) * 12553966261567770809901043038353001012500000 ≤ (14685800058285050161342751582928533976646489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18949467651719608864226168672079599904939467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14685800058285050161342751582928533976646489 : Int) - (Nat.log2 6276983130783885404950521519176500506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G020082P05LogDown_exact : rdn (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK) = q11EdgeS001G020082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogArgument = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := rfl
  have hInt10 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12553966261567770809901043038353001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14685800058285050161342751582928533976646489 : Int) * 1 * (12553966261567770809901043038353001012500000 : Int) = (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK) = N3.frac (14685800058285050161342751582928533976646489) (12553966261567770809901043038353001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12553966261567770809901043038353001012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286223619758 : Int) * 12553966261567770809901043038353001012500000 ≤ (14685800058285050161342751582928533976646489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4365966761929340234409660859914485130278464 rfl
  have hInt18 : (14685800058285050161342751582928533976646489 : Int) * 1099511627776 < ((1286223619758 : Int)+1) * 12553966261567770809901043038353001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8187999499638430575491382178438515882221535 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK)) = N3.frac (1286223619758) 1099511627776 := root129_rdn_cert (1286223619758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P05LogDown = N3.frac (643111809879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286223619758 : Int) * 549755813888 = (643111809879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK)) = q11EdgeS001G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P05LogUp_exact : rup (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK) = q11EdgeS001G020082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogArgument = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := rfl
  have hInt10 : (6276983130783885404950521519176500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12553966261567770809901043038353001012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14685800058285050161342751582928533976646489 : Int) * 1 * (12553966261567770809901043038353001012500000 : Int) = (14685800058285050161342751582928533976646489 : Int) * 6276983130783885404950521519176500506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK) = N3.frac (14685800058285050161342751582928533976646489) (12553966261567770809901043038353001012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12553966261567770809901043038353001012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286223619759 : Int)-1) * 12553966261567770809901043038353001012500000 < (14685800058285050161342751582928533976646489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4365966761929340234409660859914485130278463 rfl
  have hInt18 : (14685800058285050161342751582928533976646489 : Int) * 1099511627776 ≤ (1286223619759 : Int) * 12553966261567770809901043038353001012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8187999499638430575491382178438515882221536 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK)) = N3.frac (1286223619759) 1099511627776 := root129_rup_cert (1286223619759 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P05LogUp = N3.frac (1286223619759) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286223619759 : Int) * 1099511627776 = (1286223619759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P05LogArgument / pow2z q11EdgeS001G020082P05LogK)) = q11EdgeS001G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P05LogY_exact : logCoordinate q11EdgeS001G020082P05LogDown = q11EdgeS001G020082P05LogY := by
  have hBridge1 : q11EdgeS001G020082P05LogDown = N3.frac (643111809879) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((643111809879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (93355995991 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P05LogDown - (1 : Rat)) = N3.frac (93355995991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((643111809879 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1192867623767 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P05LogDown + (1 : Rat)) = N3.frac (1192867623767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93355995991 : Int) * 549755813888 * (1192867623767 : Int) = (93355995991 : Int) * 549755813888 * (1192867623767 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P05LogDown - (1 : Rat)) / (q11EdgeS001G020082P05LogDown + (1 : Rat))) = N3.frac (93355995991) (1192867623767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P05LogDown = ((q11EdgeS001G020082P05LogDown - (1 : Rat)) / (q11EdgeS001G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P05LogDown = N3.frac (93355995991) (1192867623767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt23 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93355995991 : Int) * 1192867623767 = (93355995991 : Int) * 1192867623767 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P05LogDown = q11EdgeS001G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P05LogH0 : Rat := ((20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452 : Rat) / 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785)
def q11EdgeS001G020082P05LogH1 : Rat := ((4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107 : Rat) / 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065)
def q11EdgeS001G020082P05LogH2 : Rat := ((2005356854632463858672723140022722346182349415362952318917125654015753943392 : Rat) / 9982900602256242023253986666522019488511631303538763956219525742702436326585)
def q11EdgeS001G020082P05LogH3 : Rat := ((201408830401195910544314964990610640515141042462415 : Rat) / 1403143988479743826420274009495287368815788809460053)
def q11EdgeS001G020082P05LogH4 : Rat := ((15730702924034064168621908 : Rat) / 140870383615321377263758611)
def q11EdgeS001G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P05LogP1 : Rat := ((8715341987471608072081 : Rat) / 1422933167831529063270289)
def q11EdgeS001G020082P05LogP2 : Rat := ((75957185958585559433253737703545957691670561 : Rat) / 2024738800115070456594911990613690286891470143521)
def q11EdgeS001G020082P05LogP3 : Rat := ((661992852035049591291146763826402682093598609879494253305393707441 : Rat) / 2881067994879146327057427609385864210248667042868330146095101224445147569)
def q11EdgeS001G020082P05LogP4 : Rat := ((5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721 : Rat) / 4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441)
def q11EdgeS001G020082P05LogP5 : Rat := ((50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401 : Rat) / 5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449)
def q11EdgeS001G020082P05LogP6 : Rat := ((438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481 : Rat) / 8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761)
theorem q11EdgeS001G020082P05LogH6_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 6 0 = q11EdgeS001G020082P05LogH6 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P05LogH5_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 5 1 = q11EdgeS001G020082P05LogH5 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1422933167831529063270289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH6)) = q11EdgeS001G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 5 0 q11EdgeS001G020082P05LogH6 q11EdgeS001G020082P05LogH5 q11EdgeS001G020082P05LogH6_exact hBridge32
theorem q11EdgeS001G020082P05LogH4_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 4 2 = q11EdgeS001G020082P05LogH4 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH4 = N3.frac (15730702924034064168621908) (140870383615321377263758611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15652264846146819695973179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (1 : Int) * (15652264846146819695973179 : Int) = (8715341987471608072081 : Int) * 1422933167831529063270289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH5) = N3.frac (8715341987471608072081) (15652264846146819695973179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15652264846146819695973179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140870383615321377263758611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15652264846146819695973179 + (8715341987471608072081 : Int) * 9) * (140870383615321377263758611 : Int) = (15730702924034064168621908 : Int) * 9 * 15652264846146819695973179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH5)) = N3.frac (15730702924034064168621908) (140870383615321377263758611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140870383615321377263758611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140870383615321377263758611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15730702924034064168621908 : Int) * 140870383615321377263758611 = (15730702924034064168621908 : Int) * 140870383615321377263758611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH5)) = q11EdgeS001G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 4 1 q11EdgeS001G020082P05LogH5 q11EdgeS001G020082P05LogH4 q11EdgeS001G020082P05LogH5_exact hBridge32
theorem q11EdgeS001G020082P05LogH3_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 3 3 = q11EdgeS001G020082P05LogH3 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH3 = N3.frac (201408830401195910544314964990610640515141042462415) (1403143988479743826420274009495287368815788809460053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH4 = N3.frac (15730702924034064168621908) (140870383615321377263758611) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140870383615321377263758611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200449141211391975202896287070755338402255544208579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (15730702924034064168621908 : Int) * (200449141211391975202896287070755338402255544208579 : Int) = (137098455686276477345525417122186016126499750548 : Int) * 1422933167831529063270289 * 140870383615321377263758611 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH4) = N3.frac (137098455686276477345525417122186016126499750548) (200449141211391975202896287070755338402255544208579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200449141211391975202896287070755338402255544208579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1403143988479743826420274009495287368815788809460053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200449141211391975202896287070755338402255544208579 + (137098455686276477345525417122186016126499750548 : Int) * 7) * (1403143988479743826420274009495287368815788809460053 : Int) = (201408830401195910544314964990610640515141042462415 : Int) * 7 * 200449141211391975202896287070755338402255544208579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH4)) = N3.frac (201408830401195910544314964990610640515141042462415) (1403143988479743826420274009495287368815788809460053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1403143988479743826420274009495287368815788809460053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1403143988479743826420274009495287368815788809460053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201408830401195910544314964990610640515141042462415 : Int) * 1403143988479743826420274009495287368815788809460053 = (201408830401195910544314964990610640515141042462415 : Int) * 1403143988479743826420274009495287368815788809460053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH4)) = q11EdgeS001G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 3 2 q11EdgeS001G020082P05LogH4 q11EdgeS001G020082P05LogH3 q11EdgeS001G020082P05LogH4_exact hBridge32
theorem q11EdgeS001G020082P05LogH2_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 2 4 = q11EdgeS001G020082P05LogH2 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH2 = N3.frac (2005356854632463858672723140022722346182349415362952318917125654015753943392) (9982900602256242023253986666522019488511631303538763956219525742702436326585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH3 = N3.frac (201408830401195910544314964990610640515141042462415) (1403143988479743826420274009495287368815788809460053) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1403143988479743826420274009495287368815788809460053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1996580120451248404650797333304403897702326260707752791243905148540487265317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (201408830401195910544314964990610640515141042462415 : Int) * (1996580120451248404650797333304403897702326260707752791243905148540487265317 : Int) = (1755346836243090804385161343663689696004630931039905534644101095053335615 : Int) * 1422933167831529063270289 * 1403143988479743826420274009495287368815788809460053 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH3) = N3.frac (1755346836243090804385161343663689696004630931039905534644101095053335615) (1996580120451248404650797333304403897702326260707752791243905148540487265317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1996580120451248404650797333304403897702326260707752791243905148540487265317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9982900602256242023253986666522019488511631303538763956219525742702436326585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1996580120451248404650797333304403897702326260707752791243905148540487265317 + (1755346836243090804385161343663689696004630931039905534644101095053335615 : Int) * 5) * (9982900602256242023253986666522019488511631303538763956219525742702436326585 : Int) = (2005356854632463858672723140022722346182349415362952318917125654015753943392 : Int) * 5 * 1996580120451248404650797333304403897702326260707752791243905148540487265317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH3)) = N3.frac (2005356854632463858672723140022722346182349415362952318917125654015753943392) (9982900602256242023253986666522019488511631303538763956219525742702436326585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9982900602256242023253986666522019488511631303538763956219525742702436326585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9982900602256242023253986666522019488511631303538763956219525742702436326585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2005356854632463858672723140022722346182349415362952318917125654015753943392 : Int) * 9982900602256242023253986666522019488511631303538763956219525742702436326585 = (2005356854632463858672723140022722346182349415362952318917125654015753943392 : Int) * 9982900602256242023253986666522019488511631303538763956219525742702436326585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH3)) = q11EdgeS001G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 2 3 q11EdgeS001G020082P05LogH3 q11EdgeS001G020082P05LogH2 q11EdgeS001G020082P05LogH3_exact hBridge32
theorem q11EdgeS001G020082P05LogH1_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 1 5 = q11EdgeS001G020082P05LogH1 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH1 = N3.frac (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107) (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH2 = N3.frac (2005356854632463858672723140022722346182349415362952318917125654015753943392) (9982900602256242023253986666522019488511631303538763956219525742702436326585) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9982900602256242023253986666522019488511631303538763956219525742702436326585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (2005356854632463858672723140022722346182349415362952318917125654015753943392 : Int) * (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) = (17477370795042310200798052528090065209334571714233856067587859011795169397609514752748774329638752 : Int) * 1422933167831529063270289 * 9982900602256242023253986666522019488511631303538763956219525742702436326585 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH2) = N3.frac (17477370795042310200798052528090065209334571714233856067587859011795169397609514752748774329638752) (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 + (17477370795042310200798052528090065209334571714233856067587859011795169397609514752748774329638752 : Int) * 3) * (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) = (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107 : Int) * 3 * 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH2)) = N3.frac (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107) (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107 : Int) * 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 = (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107 : Int) * 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH2)) = q11EdgeS001G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 1 4 q11EdgeS001G020082P05LogH2 q11EdgeS001G020082P05LogH1 q11EdgeS001G020082P05LogH2_exact hBridge32
theorem q11EdgeS001G020082P05LogH0_exact : hsum (q11EdgeS001G020082P05LogY ^ 2) 0 6 = q11EdgeS001G020082P05LogH0 := by
  have hBridge1 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt2 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge6 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge8 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P05LogH0 = N3.frac (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452) (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P05LogH1 = N3.frac (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107) (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065) := rfl
  have hInt19 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8715341987471608072081 : Int) * (4752477496833626908261404628911689801900808166160279813218346659810858201030874749628310725040083107 : Int) * (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) = (41419466672668074896953660502166209934247917080447508176249044910122185206079394189071967873253439752779482494540286435667 : Int) * 1422933167831529063270289 * 14205000378115753794181819729150799210074420783338137871452276402397189094899795704626685852131333065 := rfl
  have hBridge23 : ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH1) = N3.frac (41419466672668074896953660502166209934247917080447508176249044910122185206079394189071967873253439752779482494540286435667) (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 + (41419466672668074896953660502166209934247917080447508176249044910122185206079394189071967873253439752779482494540286435667 : Int) * 1) * (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) = (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452 : Int) * 1 * 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH1)) = N3.frac (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452) (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452 : Int) * 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 = (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452 : Int) * 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P05LogY ^ 2) * q11EdgeS001G020082P05LogH1)) = q11EdgeS001G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 0 5 q11EdgeS001G020082P05LogH1 q11EdgeS001G020082P05LogH0 q11EdgeS001G020082P05LogH1_exact hBridge32
theorem q11EdgeS001G020082P05LogP0_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P05LogP0 := by
  have hBridge1 : q11EdgeS001G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P05LogP1_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P05LogP1 := by
  have hBridge1 : q11EdgeS001G020082P05LogP1 = N3.frac (8715341987471608072081) (1422933167831529063270289) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8715341987471608072081 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP0 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8715341987471608072081 : Int) * 1422933167831529063270289 = (8715341987471608072081 : Int) * 1422933167831529063270289 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP0 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 0 q11EdgeS001G020082P05LogP0 q11EdgeS001G020082P05LogP1 q11EdgeS001G020082P05LogP0_exact hBridge19
theorem q11EdgeS001G020082P05LogP2_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P05LogP2 := by
  have hBridge1 : q11EdgeS001G020082P05LogP2 = N3.frac (75957185958585559433253737703545957691670561) (2024738800115070456594911990613690286891470143521) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP1 = N3.frac (8715341987471608072081) (1422933167831529063270289) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2024738800115070456594911990613690286891470143521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8715341987471608072081 : Int) * (8715341987471608072081 : Int) * (2024738800115070456594911990613690286891470143521 : Int) = (75957185958585559433253737703545957691670561 : Int) * 1422933167831529063270289 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP1 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (75957185958585559433253737703545957691670561) (2024738800115070456594911990613690286891470143521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024738800115070456594911990613690286891470143521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2024738800115070456594911990613690286891470143521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75957185958585559433253737703545957691670561 : Int) * 2024738800115070456594911990613690286891470143521 = (75957185958585559433253737703545957691670561 : Int) * 2024738800115070456594911990613690286891470143521 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP1 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 1 q11EdgeS001G020082P05LogP1 q11EdgeS001G020082P05LogP2 q11EdgeS001G020082P05LogP1_exact hBridge19
theorem q11EdgeS001G020082P05LogP3_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P05LogP3 := by
  have hBridge1 : q11EdgeS001G020082P05LogP3 = N3.frac (661992852035049591291146763826402682093598609879494253305393707441) (2881067994879146327057427609385864210248667042868330146095101224445147569) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP2 = N3.frac (75957185958585559433253737703545957691670561) (2024738800115070456594911990613690286891470143521) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (2024738800115070456594911990613690286891470143521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2881067994879146327057427609385864210248667042868330146095101224445147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75957185958585559433253737703545957691670561 : Int) * (8715341987471608072081 : Int) * (2881067994879146327057427609385864210248667042868330146095101224445147569 : Int) = (661992852035049591291146763826402682093598609879494253305393707441 : Int) * 2024738800115070456594911990613690286891470143521 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP2 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (661992852035049591291146763826402682093598609879494253305393707441) (2881067994879146327057427609385864210248667042868330146095101224445147569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2881067994879146327057427609385864210248667042868330146095101224445147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2881067994879146327057427609385864210248667042868330146095101224445147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (661992852035049591291146763826402682093598609879494253305393707441 : Int) * 2881067994879146327057427609385864210248667042868330146095101224445147569 = (661992852035049591291146763826402682093598609879494253305393707441 : Int) * 2881067994879146327057427609385864210248667042868330146095101224445147569 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP2 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 2 q11EdgeS001G020082P05LogP2 q11EdgeS001G020082P05LogP3 q11EdgeS001G020082P05LogP2_exact hBridge19
theorem q11EdgeS001G020082P05LogP4_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P05LogP4 := by
  have hBridge1 : q11EdgeS001G020082P05LogP4 = N3.frac (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721) (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP3 = N3.frac (661992852035049591291146763826402682093598609879494253305393707441) (2881067994879146327057427609385864210248667042868330146095101224445147569) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (2881067994879146327057427609385864210248667042868330146095101224445147569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661992852035049591291146763826402682093598609879494253305393707441 : Int) * (8715341987471608072081 : Int) * (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 : Int) = (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721 : Int) * 2881067994879146327057427609385864210248667042868330146095101224445147569 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP3 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721) (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721 : Int) * 4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 = (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721 : Int) * 4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP3 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 3 q11EdgeS001G020082P05LogP3 q11EdgeS001G020082P05LogP4 q11EdgeS001G020082P05LogP3_exact hBridge19
theorem q11EdgeS001G020082P05LogP5_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P05LogP5 := by
  have hBridge1 : q11EdgeS001G020082P05LogP5 = N3.frac (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401) (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP4 = N3.frac (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721) (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5769494098747147271286573367343464807271545028075318857354441236562817013351918954054721 : Int) * (8715341987471608072081 : Int) * (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 : Int) = (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401 : Int) * 4099567208691415236416109589942510594538072376143762733463860433592262365050446090801352338277441 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP4 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401) (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401 : Int) * 5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 = (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401 : Int) * 5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP4 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 4 q11EdgeS001G020082P05LogP4 q11EdgeS001G020082P05LogP5 q11EdgeS001G020082P05LogP4_exact hBridge19
theorem q11EdgeS001G020082P05LogP6_exact : (q11EdgeS001G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P05LogP6 := by
  have hBridge1 : q11EdgeS001G020082P05LogP6 = N3.frac (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481) (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761) := rfl
  have hBridge2 : q11EdgeS001G020082P05LogP5 = N3.frac (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401) (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449) := rfl
  have hBridge3 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hInt4 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge8 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge10 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge9.trans hBridge8
  have hInt11 : (5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50283114165280676698709201139874514239104170935857925816454807594316390559122314646011518760374135988586344401 : Int) * (8715341987471608072081 : Int) * (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 : Int) = (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481 : Int) * 5833410155001534688922394437586972966482996131761247040472415430344475169969102391942518238591155899202953270928454250449 * 1422933167831529063270289 := rfl
  have hBridge15 : (q11EdgeS001G020082P05LogP5 * (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481) (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481 : Int) * 8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 = (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481 : Int) * 8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 := rfl
  have hBridge19 : (q11EdgeS001G020082P05LogP5 * (q11EdgeS001G020082P05LogY ^ 2)) = q11EdgeS001G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05LogY ^ 2) 5 q11EdgeS001G020082P05LogP5 q11EdgeS001G020082P05LogP6 q11EdgeS001G020082P05LogP5_exact hBridge19
def q11EdgeS001G020082P05LogPositive : QI := ⟨((934575617613 : Rat) / 1099511627776), ((934575617615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P05LogPositive_exact : logPos q11EdgeS001G020082P05LogArgument q11EdgeS001G020082P05LogK = q11EdgeS001G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P05LogArgument q11EdgeS001G020082P05LogK q11EdgeS001G020082P05LogDown q11EdgeS001G020082P05LogUp q11EdgeS001G020082P05LogY q11EdgeS001G020082P05LogH0 q11EdgeS001G020082P05LogP6 q11EdgeS001G020082P05LogPositive
    q11EdgeS001G020082P05LogDown_exact q11EdgeS001G020082P05LogUp_exact q11EdgeS001G020082P05LogY_exact q11EdgeS001G020082P05LogH0_exact q11EdgeS001G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05LogDown = N3.frac (643111809879) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P05LogUp = N3.frac (1286223619759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P05LogY = N3.frac (93355995991) (1192867623767) := rfl
  have hBridge7 : q11EdgeS001G020082P05LogH0 = N3.frac (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452) (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785) := rfl
  have hBridge8 : q11EdgeS001G020082P05LogP6 = N3.frac (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481) (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (643111809879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643111809878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1192867623767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192867623766 rfl
  have hInt15 : (0 : Int) * 1192867623767 ≤ (93355995991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93355995991 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93355995991 : Int) * (20254185653752985772013050386741027538797829513633168503413168511053728649149019182269897664591608630491012566261634264241452 : Int) * (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) = (1890849674692733453836330371904276366467230769034239558649267229334539330955557680341570664655594477960359969497451750229633227568018932 : Int) * 1192867623767 * 20212766187080317697116096726238861328863581596552720995236919466143606463942939788080825696718355190738233083767093977805785 := rfl
  have hBridge21 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0) = N3.frac (1890849674692733453836330371904276366467230769034239558649267229334539330955557680341570664655594477960359969497451750229633227568018932) (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1890849674692733453836330371904276366467230769034239558649267229334539330955557680341570664655594477960359969497451750229633227568018932 : Int) * (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) = (3781699349385466907672660743808552732934461538068479117298534458669078661911115360683141329311188955920719938994903500459266455136037864 : Int) * 1 * 24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) = N3.frac (3781699349385466907672660743808552732934461538068479117298534458669078661911115360683141329311188955920719938994903500459266455136037864) (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9901460683892209361862444103632297676393221866795321909251559009668297988640839420020638254413884038955012712666656481129879025498715143792212394265797789687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93355995991 : Int) * (438234536145499061801749690921697919910125805498677965450465670020773870878028465227735535995598661548873129424710989690559098768481 : Int) * (9901460683892209361862444103632297676393221866795321909251559009668297988640839420020638254413884038955012712666656481129879025498715143792212394265797789687 : Int) = (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 1192867623767 * 8300552791116944726628520035125660217078287219382662054182568097172898336020330058277594059332574739055456690696953554053596481543205270186609761 := rfl
  have hBridge31 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) = N3.frac (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671) (9901460683892209361862444103632297676393221866795321909251559009668297988640839420020638254413884038955012712666656481129879025498715143792212394265797789687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1192867623767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93355995991 : Int) * (93355995991 : Int) * (1422933167831529063270289 : Int) = (8715341987471608072081 : Int) * 1192867623767 * 1192867623767 := rfl
  have hBridge36 : (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) = N3.frac (8715341987471608072081) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G020082P05LogY ^ 2) = (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogY) := pow_two q11EdgeS001G020082P05LogY
  have hBridge38 : (q11EdgeS001G020082P05LogY ^ 2) = N3.frac (8715341987471608072081) (1422933167831529063270289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1422933167831529063270289 - (8715341987471608072081 : Int) * 1) * (1422933167831529063270289 : Int) = (1414217825844057455198208 : Int) * 1 * 1422933167831529063270289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2)) = N3.frac (1414217825844057455198208) (1422933167831529063270289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9901460683892209361862444103632297676393221866795321909251559009668297988640839420020638254413884038955012712666656481129879025498715143792212394265797789687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1422933167831529063270289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9840815097728009319596540830808713053900584709660554855317979898786441926291562274394410739235418972854326149714354418855648715289799751698630649381245681664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1414217825844057455198208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 1422933167831529063270289 * (9840815097728009319596540830808713053900584709660554855317979898786441926291562274394410739235418972854326149714354418855648715289799751698630649381245681664 : Int) = (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 9901460683892209361862444103632297676393221866795321909251559009668297988640839420020638254413884038955012712666656481129879025498715143792212394265797789687 * (1414217825844057455198208 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))) = N3.frac (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671) (9840815097728009319596540830808713053900584709660554855317979898786441926291562274394410739235418972854326149714354418855648715289799751698630649381245681664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840815097728009319596540830808713053900584709660554855317979898786441926291562274394410739235418972854326149714354418855648715289799751698630649381245681664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * (4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 : Int) = (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 1 * 9840815097728009319596540830808713053900584709660554855317979898786441926291562274394410739235418972854326149714354418855648715289799751698630649381245681664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2)))) = N3.frac (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671) (4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G020082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G020082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G020082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286223619759 : Int) * 549755813888 - (643111809879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286223619758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (643111809879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1286223619758 : Int) = (1 : Int) * 1099511627776 * (643111809879 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) / q11EdgeS001G020082P05LogDown) = N3.frac (1) (1286223619758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3781699349385466907672660743808552732934461538068479117298534458669078661911115360683141329311188955920719938994903500459266455136037864 : Int) * 4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 - (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095) * (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) = (11576074960786835729484063881587707612451333991302567683585299868108626690237784025486485621019093231632756904412159700659892564453442097602369034926703282311 : Int) * 24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 * 4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) = N3.frac (11576074960786835729484063881587707612451333991302567683585299868108626690237784025486485621019093231632756904412159700659892564453442097602369034926703282311) (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G020082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11576074960786835729484063881587707612451333991302567683585299868108626690237784025486485621019093231632756904412159700659892564453442097602369034926703282311 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480) * (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Int) = (5982835221891515554644631007440487588532411027907327139629200160543383925788757337744880036991163033757260814302157290416113753724146341759772808498811104591150684597189591 : Int) * 73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogK : Rat) * L2.lo)) = N3.frac (5982835221891515554644631007440487588532411027907327139629200160543383925788757337744880036991163033757260814302157290416113753724146341759772808498811104591150684597189591) (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3781699349385466907672660743808552732934461538068479117298534458669078661911115360683141329311188955920719938994903500459266455136037864 : Int) * 4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 + (40911821599516955006258405382471520106042743778440225898393709599542494376406777049784361600413344841201565721140943289885477555178885273159671 : Int) * 24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095) * (6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680 : Int) = (1052370450980733007648368126385263214964800739718704451445332097716870772865979118210707074939144251134615391341581431602866072068376241993547672862263461131 : Int) * 24111154371340463546934315930554678432613328509584756372326395448767870049823195950484333098179736566228606145149438054172162589576092095 * 4920407548864004659798270415404356526950292354830277427658989949393220963145781137197205369617709486427163074857177209427824357644899875849315324690622840832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) = N3.frac (1052370450980733007648368126385263214964800739718704451445332097716870772865979118210707074939144251134615391341581431602866072068376241993547672862263461131) (6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286223619758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1052370450980733007648368126385263214964800739718704451445332097716870772865979118210707074939144251134615391341581431602866072068376241993547672862263461131 : Int) * 1286223619758 + (1 : Int) * 6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680) * (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) = (11576074960845445107054973569972925971286741519282404639394685463406732146070890297746456483206170400100607822884133590860939899162776134996147649167119579001 : Int) * 6709646657541824536088550566460486173114035029314014674080440840081664949744247005268916413115058390582495102077968921947033214970318012521793624578122055680 * 1286223619758 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) / q11EdgeS001G020082P05LogDown)) = N3.frac (11576074960845445107054973569972925971286741519282404639394685463406732146070890297746456483206170400100607822884133590860939899162776134996147649167119579001) (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G020082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11576074960845445107054973569972925971286741519282404639394685463406732146070890297746456483206170400100607822884133590860939899162776134996147649167119579001 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480) * (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Int) = (5982835221897104980460663016719564968591880402011913006911461053470607094853087545712721106845352323377260604399988971905815480716962474833121424107511837282699959983080489 : Int) * 73806113232960069896974056231065347904254385322454161414884849240898314447186717057958080544265642296407446122857658141417365364673498137739729870359342612480 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) / q11EdgeS001G020082P05LogDown)) + ((q11EdgeS001G020082P05LogK : Rat) * L2.hi)) = N3.frac (5982835221897104980460663016719564968591880402011913006911461053470607094853087545712721106845352323377260604399988971905815480716962474833121424107511837282699959983080489) (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934575617613 : Int) * 7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 ≤ (5982835221891515554644631007440487588532411027907327139629200160543383925788757337744880036991163033757260814302157290416113753724146341759772808498811104591150684597189591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6807664106578438585100524050796635444545252414825766829048049309964057749436685203182455109946134155193065179326213507461419258261566169020866175980452186352698075293679616 rfl
  have hInt114 : (5982835221891515554644631007440487588532411027907327139629200160543383925788757337744880036991163033757260814302157290416113753724146341759772808498811104591150684597189591 : Int) * 1099511627776 < ((934575617613 : Int)+1) * 7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231035351826109096419371143358613951230960785023758757546041079373321176572179872687875752505957280850430582817651900617476822201223188902615752879195813647301924706320383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogK : Rat) * L2.lo))) = N3.frac (934575617613) 1099511627776 := root129_rdn_cert (934575617613 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934575617615 : Int)-1) * 7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 < (5982835221897104980460663016719564968591880402011913006911461053470607094853087545712721106845352323377260604399988971905815480716962474833121424107511837282699959983080489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5914603325492442543338935265289961253322148616859616874372351042169632645317359903157113050405112414394807819987462525972147111550142762136047917250005685206889879216062463 rfl
  have hInt118 : (5982835221897104980460663016719564968591880402011913006911461053470607094853087545712721106845352323377260604399988971905815480716962474833121424107511837282699959983080489 : Int) * 1099511627776 ≤ (934575617615 : Int) * 7038699458404547681519895194155249395776213199849525586594090389337378926008865075870330862452091436043495762143865408078896080462789357923481928859648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124096132912105138180959928865288142454064582989908712221739347167746280691505172713217812046979021648687942156402882106748968912646595787434011609642314793110120783937536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) / q11EdgeS001G020082P05LogDown)) + ((q11EdgeS001G020082P05LogK : Rat) * L2.hi))) = N3.frac (934575617615) 1099511627776 := root129_rup_cert (934575617615 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G020082P05LogPositive.lo = N3.frac (934575617613) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G020082P05LogPositive.hi = N3.frac (934575617615) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934575617613 : Int) * 1099511627776 = (934575617613 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogK : Rat) * L2.lo))) = q11EdgeS001G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934575617615 : Int) * 1099511627776 = (934575617615 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G020082P05LogY * q11EdgeS001G020082P05LogP6) / ((1 : Rat) - (q11EdgeS001G020082P05LogY ^ 2))))) + ((q11EdgeS001G020082P05LogUp - q11EdgeS001G020082P05LogDown) / q11EdgeS001G020082P05LogDown)) + ((q11EdgeS001G020082P05LogK : Rat) * L2.hi))) = q11EdgeS001G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G020082P05LogValue : QI := ⟨((934575617613 : Rat) / 1099511627776), ((934575617615 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P05LogValue_exact : logI q11EdgeS001G020082P05LogArgument = q11EdgeS001G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P05LogArgument q11EdgeS001G020082P05LogK q11EdgeS001G020082P05LogPositive q11EdgeS001G020082P05LogValue q11EdgeS001G020082P05LogK_exact q11EdgeS001G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05LogArgument = N3.frac (14685800058285050161342751582928533976646489) (6276983130783885404950521519176500506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6276983130783885404950521519176500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6276983130783885404950521519176500506249999 rfl
  have hInt7 : (0 : Int) * 6276983130783885404950521519176500506250000 < (14685800058285050161342751582928533976646489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14685800058285050161342751582928533976646488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P05LogPositive.lo = N3.frac (934575617613) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082P05LogPositive.hi = N3.frac (934575617615) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082P05LogValue.lo = N3.frac (934575617613) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082P05LogValue.hi = N3.frac (934575617615) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934575617613 : Int) * 1099511627776 = (934575617613 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082P05LogPositive.lo = q11EdgeS001G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (934575617615 : Int) * 1099511627776 = (934575617615 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082P05LogPositive.hi = q11EdgeS001G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P05AtanMagnitude : Rat := ((3822973337505961136933 : Rat) / 265847548425000000000)
def q11EdgeS001G020082P05AtanReduced : Rat := ((265847548425000000000 : Rat) / 3822973337505961136933)
def q11EdgeS001G020082P05AtanRatio : Rat := ((265847548425000000000 : Rat) / 3822973337505961136933)
def q11EdgeS001G020082P05AtanDown : Rat := ((76459458359 : Rat) / 1099511627776)
def q11EdgeS001G020082P05AtanUp : Rat := ((9557432295 : Rat) / 137438953472)
def q11EdgeS001G020082P05AtanIndex : Nat := 0
theorem q11EdgeS001G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P05AtanArgument = q11EdgeS001G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P05AtanArgument = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt5 : (0 : Int) * 265847548425000000000 ≤ (3822973337505961136933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3822973337505961136933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P05AtanMagnitude = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hInt8 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3822973337505961136933 : Int) * 265847548425000000000 = (3822973337505961136933 : Int) * 265847548425000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P05AtanArgument = q11EdgeS001G020082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P05AtanMagnitude = q11EdgeS001G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P05AtanMagnitude = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt5 : (1 : Int) * 265847548425000000000 < (3822973337505961136933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557125789080961136932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (265847548425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 265847548425000000000 * (3822973337505961136933 : Int) = (265847548425000000000 : Int) * 1 * (3822973337505961136933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P05AtanMagnitude) = N3.frac (265847548425000000000) (3822973337505961136933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P05AtanReduced = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hInt14 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (265847548425000000000 : Int) * 3822973337505961136933 = (265847548425000000000 : Int) * 3822973337505961136933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P05AtanMagnitude) = q11EdgeS001G020082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P05AtanIndex_exact : atIdx q11EdgeS001G020082P05AtanReduced = q11EdgeS001G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P05AtanReduced = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3822973337505961136933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3822973337505961136932 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (265847548425000000000 : Int) * 8 < (1 : Int) * 3822973337505961136933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1696192950105961136932 rfl
  have hBridge13 : q11EdgeS001G020082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P05AtanIndex]
theorem q11EdgeS001G020082P05AtanRatio_exact : (q11EdgeS001G020082P05AtanReduced - (q11EdgeS001G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P05AtanReduced * ((q11EdgeS001G020082P05AtanIndex : Rat) / 4)) = q11EdgeS001G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P05AtanReduced = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((265847548425000000000 : Int) * 1 - (0 : Int) * 3822973337505961136933) * (3822973337505961136933 : Int) = (265847548425000000000 : Int) * 3822973337505961136933 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P05AtanReduced - ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (265847548425000000000) (3822973337505961136933) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265847548425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3822973337505961136933 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P05AtanReduced * ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P05AtanReduced * ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (265847548425000000000 : Int) * 1 * (3822973337505961136933 : Int) = (265847548425000000000 : Int) * 3822973337505961136933 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P05AtanReduced - ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P05AtanReduced * ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (265847548425000000000) (3822973337505961136933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P05AtanRatio = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hInt35 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3822973337505961136933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (265847548425000000000 : Int) * 3822973337505961136933 = (265847548425000000000 : Int) * 3822973337505961136933 := rfl
  have hBridge38 : ((q11EdgeS001G020082P05AtanReduced - ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P05AtanReduced * ((q11EdgeS001G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P05AtanDown_exact : rdn q11EdgeS001G020082P05AtanRatio = q11EdgeS001G020082P05AtanDown := by
  have hBridge1 : q11EdgeS001G020082P05AtanRatio = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hInt2 : 0 < (3822973337505961136933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76459458359 : Int) * 3822973337505961136933 ≤ (265847548425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2426446589198989527053 rfl
  have hInt4 : (265847548425000000000 : Int) * 1099511627776 < ((76459458359 : Int)+1) * 3822973337505961136933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1396526748306971609879 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P05AtanRatio) = N3.frac (76459458359) 1099511627776 := root129_rdn_cert (76459458359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76459458359 : Int) * 1099511627776 = (76459458359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P05AtanRatio) = q11EdgeS001G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P05AtanUp_exact : rup q11EdgeS001G020082P05AtanRatio = q11EdgeS001G020082P05AtanUp := by
  have hBridge1 : q11EdgeS001G020082P05AtanRatio = N3.frac (265847548425000000000) (3822973337505961136933) := rfl
  have hInt2 : 0 < (3822973337505961136933 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76459458360 : Int)-1) * 3822973337505961136933 < (265847548425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2426446589198989527052 rfl
  have hInt4 : (265847548425000000000 : Int) * 1099511627776 ≤ (76459458360 : Int) * 3822973337505961136933 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1396526748306971609880 rfl
  have hBridge5 : (rup q11EdgeS001G020082P05AtanRatio) = N3.frac (76459458360) 1099511627776 := root129_rup_cert (76459458360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P05AtanUp = N3.frac (9557432295) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76459458360 : Int) * 137438953472 = (9557432295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P05AtanRatio) = q11EdgeS001G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P05AtanH0 : Rat := ((8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G020082P05AtanH1 : Rat := ((2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G020082P05AtanH2 : Rat := ((1220211574967394596526063057722511831221475389856103571506806983749649205493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G020082P05AtanH3 : Rat := ((144146622375395669034804181901050396673361997079455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082P05AtanH4 : Rat := ((13245569576807956027012007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P05AtanP1 : Rat := ((5846048772551654972881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082P05AtanP2 : Rat := ((34176286251052711737861649913368336845440161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082P05AtanP3 : Rat := ((199796236288340707427393861233392450862856932875367657104963273841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082P05AtanP4 : Rat := ((1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082P05AtanP5 : Rat := ((6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082P05AtanP6 : Rat := ((39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082P05AtanH6_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 6 0 = q11EdgeS001G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P05AtanH5_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 5 1 = q11EdgeS001G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5846048772551654972881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH6)) = q11EdgeS001G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 5 0 q11EdgeS001G020082P05AtanH6 q11EdgeS001G020082P05AtanH5 q11EdgeS001G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b526203db6f91fc2 : q11EdgeS001G020082P05AtanH4 = N3.frac (13245569576807956027012007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanH4_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 4 2 = q11EdgeS001G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH4 = N3.frac (13245569576807956027012007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b526203db6f91fc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5846048772551654972881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5846048772551654972881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH5) = N3.frac (-5846048772551654972881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5846048772551654972881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245569576807956027012007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH5)) = N3.frac (13245569576807956027012007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245569576807956027012007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245569576807956027012007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH5)) = q11EdgeS001G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 4 1 q11EdgeS001G020082P05AtanH5 q11EdgeS001G020082P05AtanH4 q11EdgeS001G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2c7b6e6fb537fc9 : q11EdgeS001G020082P05AtanH3 = N3.frac (144146622375395669034804181901050396673361997079455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanH3_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 3 3 = q11EdgeS001G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH3 = N3.frac (144146622375395669034804181901050396673361997079455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2c7b6e6fb537fc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH4 = N3.frac (13245569576807956027012007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b526203db6f91fc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5846048772551654972881 : Int) * (13245569576807956027012007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-77434245766245695337230933980231753225046382167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH4) = N3.frac (-77434245766245695337230933980231753225046382167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-77434245766245695337230933980231753225046382167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144146622375395669034804181901050396673361997079455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH4)) = N3.frac (144146622375395669034804181901050396673361997079455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144146622375395669034804181901050396673361997079455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144146622375395669034804181901050396673361997079455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH4)) = q11EdgeS001G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 3 2 q11EdgeS001G020082P05AtanH4 q11EdgeS001G020082P05AtanH3 q11EdgeS001G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e64cdd303473439e : q11EdgeS001G020082P05AtanH2 = N3.frac (1220211574967394596526063057722511831221475389856103571506806983749649205493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanH2_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 2 4 = q11EdgeS001G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH2 = N3.frac (1220211574967394596526063057722511831221475389856103571506806983749649205493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e64cdd303473439e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH3 = N3.frac (144146622375395669034804181901050396673361997079455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2c7b6e6fb537fc9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5846048772551654972881 : Int) * (144146622375395669034804181901050396673361997079455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-842688184805148775032422058466140049394190135740073294293222749227259855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH3) = N3.frac (-842688184805148775032422058466140049394190135740073294293222749227259855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-842688184805148775032422058466140049394190135740073294293222749227259855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220211574967394596526063057722511831221475389856103571506806983749649205493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH3)) = N3.frac (1220211574967394596526063057722511831221475389856103571506806983749649205493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220211574967394596526063057722511831221475389856103571506806983749649205493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220211574967394596526063057722511831221475389856103571506806983749649205493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH3)) = q11EdgeS001G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 2 3 q11EdgeS001G020082P05AtanH3 q11EdgeS001G020082P05AtanH2 q11EdgeS001G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73809074fe6eef55 : q11EdgeS001G020082P05AtanH1 = N3.frac (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanH1_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 1 5 = q11EdgeS001G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH1 = N3.frac (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73809074fe6eef55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH2 = N3.frac (1220211574967394596526063057722511831221475389856103571506806983749649205493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e64cdd303473439e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5846048772551654972881 : Int) * (1220211574967394596526063057722511831221475389856103571506806983749649205493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7133416380091458904358346769199066660585385664772180196208060875222575544130442444745504111235333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH2) = N3.frac (-7133416380091458904358346769199066660585385664772180196208060875222575544130442444745504111235333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7133416380091458904358346769199066660585385664772180196208060875222575544130442444745504111235333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH2)) = N3.frac (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH2)) = q11EdgeS001G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 1 4 q11EdgeS001G020082P05AtanH2 q11EdgeS001G020082P05AtanH1 q11EdgeS001G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f0fd89b1d4e5f7e : q11EdgeS001G020082P05AtanH0 = N3.frac (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanH0_exact : hsum (-q11EdgeS001G020082P05AtanDown ^ 2) 0 6 = q11EdgeS001G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge8 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (-5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P05AtanH0 = N3.frac (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f0fd89b1d4e5f7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P05AtanH1 = N3.frac (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73809074fe6eef55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5846048772551654972881 : Int) * (2459931610108559686261891723856633625705538337657161769092624996159441207732509392831775706300509947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14380880169836161646223589541839809858797659595980113373361055309858628014904272709046459327002219841687417519648755747307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH1) = N3.frac (-14380880169836161646223589541839809858797659595980113373361055309858628014904272709046459327002219841687417519648755747307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14380880169836161646223589541839809858797659595980113373361055309858628014904272709046459327002219841687417519648755747307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH1)) = N3.frac (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P05AtanDown ^ 2)) * q11EdgeS001G020082P05AtanH1)) = q11EdgeS001G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P05AtanDown ^ 2) 0 5 q11EdgeS001G020082P05AtanH1 q11EdgeS001G020082P05AtanH0 q11EdgeS001G020082P05AtanH1_exact hBridge33
theorem q11EdgeS001G020082P05AtanP0_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fc8d69bafe770068 : q11EdgeS001G020082P05AtanP1 = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP1_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP1 = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc8d69bafe770068
  have hBridge2 : q11EdgeS001G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP0 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5846048772551654972881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5846048772551654972881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP0 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 0 q11EdgeS001G020082P05AtanP0 q11EdgeS001G020082P05AtanP1 q11EdgeS001G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e8f75971e34e28f : q11EdgeS001G020082P05AtanP2 = N3.frac (34176286251052711737861649913368336845440161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP2_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP2 = N3.frac (34176286251052711737861649913368336845440161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e8f75971e34e28f
  have hBridge2 : q11EdgeS001G020082P05AtanP1 = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fc8d69bafe770068
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5846048772551654972881 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34176286251052711737861649913368336845440161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP1 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (34176286251052711737861649913368336845440161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34176286251052711737861649913368336845440161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34176286251052711737861649913368336845440161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP1 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 1 q11EdgeS001G020082P05AtanP1 q11EdgeS001G020082P05AtanP2 q11EdgeS001G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c3237681a0dd34a : q11EdgeS001G020082P05AtanP3 = N3.frac (199796236288340707427393861233392450862856932875367657104963273841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP3_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP3 = N3.frac (199796236288340707427393861233392450862856932875367657104963273841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c3237681a0dd34a
  have hBridge2 : q11EdgeS001G020082P05AtanP2 = N3.frac (34176286251052711737861649913368336845440161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e8f75971e34e28f
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34176286251052711737861649913368336845440161 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (199796236288340707427393861233392450862856932875367657104963273841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP2 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (199796236288340707427393861233392450862856932875367657104963273841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199796236288340707427393861233392450862856932875367657104963273841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (199796236288340707427393861233392450862856932875367657104963273841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP2 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 2 q11EdgeS001G020082P05AtanP2 q11EdgeS001G020082P05AtanP3 q11EdgeS001G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b98b87b5004272c1 : q11EdgeS001G020082P05AtanP4 = N3.frac (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP4_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP4 = N3.frac (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b98b87b5004272c1
  have hBridge2 : q11EdgeS001G020082P05AtanP3 = N3.frac (199796236288340707427393861233392450862856932875367657104963273841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c3237681a0dd34a
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199796236288340707427393861233392450862856932875367657104963273841 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP3 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP3 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 3 q11EdgeS001G020082P05AtanP3 q11EdgeS001G020082P05AtanP4 q11EdgeS001G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c4ec0691452db01 : q11EdgeS001G020082P05AtanP5 = N3.frac (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP5_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP5 = N3.frac (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c4ec0691452db01
  have hBridge2 : q11EdgeS001G020082P05AtanP4 = N3.frac (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b98b87b5004272c1
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1168018541913894617884897622676159658556088102540108987222531404376420795053257831705921 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP4 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP4 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 4 q11EdgeS001G020082P05AtanP4 q11EdgeS001G020082P05AtanP5 q11EdgeS001G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93a16706445583bd : q11EdgeS001G020082P05AtanP6 = N3.frac (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanP6_exact : (q11EdgeS001G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P05AtanP6 = N3.frac (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93a16706445583bd
  have hBridge2 : q11EdgeS001G020082P05AtanP5 = N3.frac (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c4ec0691452db01
  have hBridge3 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (76459458359 : Int) * (76459458359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5846048772551654972881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P05AtanDown ^ 2) = (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanDown) := pow_two q11EdgeS001G020082P05AtanDown
  have hBridge10 : (q11EdgeS001G020082P05AtanDown ^ 2) = N3.frac (5846048772551654972881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6828293363273297397687429681658067581194636372064399227322653977847240152069806880054731535279442711222128401 : Int) * (5846048772551654972881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P05AtanP5 * (q11EdgeS001G020082P05AtanDown ^ 2)) = N3.frac (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P05AtanP5 * (q11EdgeS001G020082P05AtanDown ^ 2)) = q11EdgeS001G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P05AtanDown ^ 2) 5 q11EdgeS001G020082P05AtanP5 q11EdgeS001G020082P05AtanP6 q11EdgeS001G020082P05AtanP5_exact hBridge19
def q11EdgeS001G020082P05AtanSeries : QI := ⟨((10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Rat) / (45045 * 2 ^ 520)), ((10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082P05AtanShifted : QI := ⟨((10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Rat) / (45045 * 2 ^ 520)), ((10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082P05AtanPositive : QI := ⟨((4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G020082P05AtanValue : QI := ⟨((206346532179 : Rat) / 137438953472), ((825386128717 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_877262befb775913 : q11EdgeS001G020082P05AtanSeries.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e22aadf66475823 : q11EdgeS001G020082P05AtanSeries.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanSeries_exact : atser q11EdgeS001G020082P05AtanRatio = q11EdgeS001G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P05AtanRatio q11EdgeS001G020082P05AtanDown q11EdgeS001G020082P05AtanUp q11EdgeS001G020082P05AtanH0 q11EdgeS001G020082P05AtanP6 q11EdgeS001G020082P05AtanSeries
    q11EdgeS001G020082P05AtanDown_exact q11EdgeS001G020082P05AtanUp_exact q11EdgeS001G020082P05AtanH0_exact q11EdgeS001G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05AtanDown = N3.frac (76459458359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P05AtanUp = N3.frac (9557432295) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G020082P05AtanH0 = N3.frac (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f0fd89b1d4e5f7e
  have hBridge7 : q11EdgeS001G020082P05AtanP6 = N3.frac (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_93a16706445583bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (76459458359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76459458359 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (76459458359 : Int) * (8933114947401302101511536341448596334693632912557279358584873615103485382273450466682674689788675366083717073365921308800533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (683021130336990333292900503857104157191507852700105189320050373341282734061702082708573082310640466662847046478959008279905133150505347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) = N3.frac (683021130336990333292900503857104157191507852700105189320050373341282734061702082708573082310640466662847046478959008279905133150505347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (76459458359 : Int) * (39918536034986472142281437087606203800085589990512408601221192516709009528983053810271878215045560883674790821508409929420754893281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) = N3.frac (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat)) = N3.frac (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((683021130336990333292900503857104157191507852700105189320050373341282734061702082708573082310640466662847046478959008279905133150505347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) - ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat))) = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((683021130336990333292900503857104157191507852700105189320050373341282734061702082708573082310640466662847046478959008279905133150505347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3052149643719289133891081062258504774442711728515530710517865205779634925801414006423138958851995309673131911715157670566848337753164108385879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10734384437487845053820900617129868951802709173353223016169579096553363531741730607736065573792307279004931198462601392054294493325365886076025107133135902070671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) + ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat))) = N3.frac (10734384437487845053820900617129868951802709173353223016169579096553363531741730607736065573792307279004931198462601392054294493325365886076025107133135902070671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9557432295 : Int) * 1099511627776 - (76459458359 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082P05AtanUp - q11EdgeS001G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10734384437487845053820900617129868951802709173353223016169579096553363531741730607736065573792307279004931198462601392054294493325365886076025107133135902070671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) + ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P05AtanUp - q11EdgeS001G020082P05AtanDown)) = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P05AtanSeries.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_877262befb775913
  have hBridge52 : q11EdgeS001G020082P05AtanSeries.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e22aadf66475823
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) - ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat))) = q11EdgeS001G020082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanH0) + ((q11EdgeS001G020082P05AtanDown * q11EdgeS001G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P05AtanUp - q11EdgeS001G020082P05AtanDown)) = q11EdgeS001G020082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a36a0612ad305e9 : q11EdgeS001G020082P05AtanShifted.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_400a970174ec45ad : q11EdgeS001G020082P05AtanShifted.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanShifted_exact : atanS q11EdgeS001G020082P05AtanReduced = q11EdgeS001G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P05AtanReduced q11EdgeS001G020082P05AtanRatio q11EdgeS001G020082P05AtanIndex q11EdgeS001G020082P05AtanSeries q11EdgeS001G020082P05AtanShifted
    q11EdgeS001G020082P05AtanIndex_exact q11EdgeS001G020082P05AtanRatio_exact q11EdgeS001G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05AtanSeries.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_877262befb775913
  have hBridge5 : q11EdgeS001G020082P05AtanSeries.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e22aadf66475823
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P05AtanSeries.lo) = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P05AtanSeries.hi) = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P05AtanShifted.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a36a0612ad305e9
  have hBridge17 : q11EdgeS001G020082P05AtanShifted.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_400a970174ec45ad
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P05AtanSeries.lo) = q11EdgeS001G020082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P05AtanSeries.hi) = q11EdgeS001G020082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_952627aec658dfbe : q11EdgeS001G020082P05AtanPositive.lo = N3.frac (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8bfdf517908f53d : q11EdgeS001G020082P05AtanPositive.hi = N3.frac (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P05AtanPositive_exact : atanP q11EdgeS001G020082P05AtanMagnitude = q11EdgeS001G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P05AtanMagnitude q11EdgeS001G020082P05AtanReduced q11EdgeS001G020082P05AtanShifted q11EdgeS001G020082P05AtanPositive
    q11EdgeS001G020082P05AtanReduced_exact q11EdgeS001G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05AtanMagnitude = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt7 : (1 : Int) * 265847548425000000000 < (3822973337505961136933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557125789080961136932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P05AtanShifted.lo = N3.frac (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a36a0612ad305e9
  have hBridge24 : q11EdgeS001G020082P05AtanShifted.hi = N3.frac (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_400a970174ec45ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10734384437628464217269884487192452999018742349595668619505922722043814256988055477711201916150626467417426194303495796166658254653691340140498647944757743048591 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P05AtanShifted.hi) = N3.frac (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10734384437487823902423869642456171086610947721915136128177300483925539642935854554866029769993242766651946354135105357250146307282708857817044477705864787929201 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P05AtanShifted.lo) = N3.frac (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P05AtanPositive.lo = N3.frac (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_952627aec658dfbe
  have hBridge46 : q11EdgeS001G020082P05AtanPositive.hi = N3.frac (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8bfdf517908f53d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P05AtanShifted.hi) = q11EdgeS001G020082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P05AtanShifted.lo) = q11EdgeS001G020082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P05AtanValue_exact : atanI q11EdgeS001G020082P05AtanArgument = q11EdgeS001G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P05AtanArgument q11EdgeS001G020082P05AtanMagnitude q11EdgeS001G020082P05AtanPositive q11EdgeS001G020082P05AtanValue
    q11EdgeS001G020082P05AtanMagnitude_exact q11EdgeS001G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05AtanArgument = N3.frac (3822973337505961136933) (265847548425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (265847548425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265847548424999999999 rfl
  have hInt7 : (0 : Int) * 265847548425000000000 ≤ (3822973337505961136933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3822973337505961136933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P05AtanPositive.lo = N3.frac (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_952627aec658dfbe
  have hBridge10 : q11EdgeS001G020082P05AtanPositive.hi = N3.frac (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8bfdf517908f53d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1650772257432 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2411513436351292560458985132871377064715295064524279012907767261844453695314349630033885085162350778380437108892874587461489804922341983644608380313690322880112748749737951232 rfl
  have hInt13 : (4427532460880155106948155804293316412443420926540740387041692155603157955049051699126167564125117193742895320905146642056967675087840062648687244417528604386394451750384280557 : Int) * 1099511627776 < ((1650772257432 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 537484162302341650235897465000607011516677754755918055937729931673353241866621676460452941014056276796796704837644280510714021499846166957135290191578515519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P05AtanPositive.lo) = N3.frac (1650772257432) 1099511627776 := root129_rdn_cert (1650772257432 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1650772257434 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2411957029509441336463795871793762745075367224414950318717215281456542237063380795829816176744914517335387845534219347577748423862112740848792354313122342585878453218101428223 rfl
  have hInt17 : (4427532460882837608085299451892302851174351139160847768576428341074800689471118100400709497716916972546437106864435782567314902722986310902493541149716086184008234495000468499 : Int) * 1099511627776 ≤ (1650772257434 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 537040569144192874231086726078221331156605594865246750128281912061264700117590510664521849431492537841845968196299520394455402560075409752951316192146495814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G020082P05AtanPositive.hi) = N3.frac (1650772257434) 1099511627776 := root129_rup_cert (1650772257434 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P05AtanValue.lo = N3.frac (206346532179) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G020082P05AtanValue.hi = N3.frac (825386128717) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650772257432 : Int) * 137438953472 = (206346532179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P05AtanPositive.lo) = q11EdgeS001G020082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650772257434 : Int) * 549755813888 = (825386128717 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P05AtanPositive.hi) = q11EdgeS001G020082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P05 : EV := ⟨⟨((-789545900213 : Rat) / 1099511627776), ((-789545900211 : Rat) / 1099511627776)⟩, ⟨((934575617613 : Rat) / 2199023255552), ((934575617615 : Rat) / 2199023255552)⟩, ⟨((206346532179 : Rat) / 137438953472), ((825386128717 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G020082P05AtU_exact : edge q11EdgeS001G020082P05U q11EdgeS001G020082Y = q11EdgeS001G020082P05 := by
  refine q11Edge082_exact q11EdgeS001G020082P05U q11EdgeS001G020082Y q11EdgeS001G020082P05LogArgument q11EdgeS001G020082P05AtanArgument q11EdgeS001G020082P05LogValue q11EdgeS001G020082P05AtanValue q11EdgeS001G020082P05
    q11EdgeS001G020082P05LogArgument_exact q11EdgeS001G020082P05AtanArgument_exact q11EdgeS001G020082P05LogValue_exact q11EdgeS001G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P05U = N3.frac (3822973337505961136933) (2505390813981700022500) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (2505390813981700022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505390813981700022499 rfl
  have hInt18 : (0 : Int) * 2505390813981700022500 ≤ (3822973337505961136933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3822973337505961136933 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P05LogValue.lo = N3.frac (934575617613) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082P05LogValue.hi = N3.frac (934575617615) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934575617613 : Int) * (2199023255552 : Int) = (934575617613 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) = N3.frac (934575617613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (934575617615 : Int) * (2199023255552 : Int) = (934575617615 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) = N3.frac (934575617615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P05AtanValue.lo = N3.frac (206346532179) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G020082P05AtanValue.hi = N3.frac (825386128717) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934575617613 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264447637939 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264447637939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3822973337505961136933 : Int) * (-1264447637939 : Int) * (5509412664192113223229421649920000 : Int) = (-4833949606513187996926862784901087 : Int) * 2505390813981700022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4833949606513187996926862784901087) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076057160975022113911996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (206346532179 : Int) * (1076057160975022113911996416 : Int) = (171427249080586010212734375 : Int) * 1002156325592680009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.lo) = N3.frac (171427249080586010212734375) (1076057160975022113911996416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076057160975022113911996416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4833949606513187996926862784901087 : Int) * 1076057160975022113911996416 + (171427249080586010212734375 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-3956242091220587624637662784901087 : Int) * 5509412664192113223229421649920000 * 1076057160975022113911996416 := rfl
  have hBridge57 : ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.lo)) = N3.frac (-3956242091220587624637662784901087) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((934575617615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264447637937 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1264447637937) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2505390813981700022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3822973337505961136933 : Int) * (-1264447637937 : Int) * (5509412664192113223229421649920000 : Int) = (-4833949606505542050251850862627221 : Int) * 2505390813981700022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4833949606505542050251850862627221) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (825386128717 : Int) * (4304228643900088455647985664 : Int) = (685708996323174814439765625 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.hi) = N3.frac (685708996323174814439765625) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5509412664192113223229421649920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4833949606505542050251850862627221 : Int) * 4304228643900088455647985664 + (685708996323174814439765625 : Int) * 5509412664192113223229421649920000) * (5509412664192113223229421649920000 : Int) = (-3956242091211878287768950862627221 : Int) * 5509412664192113223229421649920000 * 4304228643900088455647985664 := rfl
  have hBridge77 : ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.hi)) = N3.frac (-3956242091211878287768950862627221) (5509412664192113223229421649920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-789545900213 : Int) * 5509412664192113223229421649920000 ≤ (-3956242091220587624637662784901087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590127360896848790666616911167488 rfl
  have hInt80 : (-3956242091220587624637662784901087 : Int) * 1099511627776 < ((-789545900213 : Int)+1) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4919285303295264432562804738752511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.lo))) = N3.frac (-789545900213) 1099511627776 := root129_rdn_cert (-789545900213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5509412664192113223229421649920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-789545900211 : Int)-1) * 5509412664192113223229421649920000 < (-3956242091211878287768950862627221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4656731854071712031193592185749503 rfl
  have hInt84 : (-3956242091211878287768950862627221 : Int) * 1099511627776 ≤ (-789545900211 : Int) * 5509412664192113223229421649920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 852680810120401192035829464170496 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.hi))) = N3.frac (-789545900211) 1099511627776 := root129_rup_cert (-789545900211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P05.g.lo = N3.frac (-789545900213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-789545900213 : Int) * 1099511627776 = (-789545900213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.lo))) = q11EdgeS001G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P05.g.hi = N3.frac (-789545900211) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-789545900211 : Int) * 1099511627776 = (-789545900211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P05AtanValue.hi))) = q11EdgeS001G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P05.l.lo = N3.frac (934575617613) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934575617613 : Int) * 2199023255552 = (934575617613 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.lo) = q11EdgeS001G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P05.l.hi = N3.frac (934575617615) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (934575617615 : Int) * 2199023255552 = (934575617615 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P05LogValue.hi) = q11EdgeS001G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P05.a.lo = N3.frac (206346532179) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206346532179 : Int) * 137438953472 = (206346532179 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G020082P05AtanValue.lo = q11EdgeS001G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P05.a.hi = N3.frac (825386128717) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825386128717 : Int) * 549755813888 = (825386128717 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G020082P05AtanValue.hi = q11EdgeS001G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P05_exact : edge (q11EdgeS001G020082X - pinnedEdge 5) q11EdgeS001G020082Y = q11EdgeS001G020082P05 := by
  rw [q11EdgeS001G020082P05U_exact]
  exact q11EdgeS001G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
