/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082F03U : Rat := ((29532416296409394777309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082F03LogArgument : Rat := ((872166870857177368465665309338615885701281481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082F03AtanArgument : Rat := ((29532416296409394777309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082F03U_exact : q11EdgeS000G006082X + frequencyEdge 3 = q11EdgeS000G006082F03U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 2 + (7 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (29532416296409394777309 : Int) * 5000124275004297205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G006082X + frequencyEdge 3) = N3.frac (29532416296409394777309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082F03U = N3.frac (29532416296409394777309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29532416296409394777309 : Int) * 5000124275004297205000 = (29532416296409394777309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X + frequencyEdge 3) = q11EdgeS000G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082F03LogArgument_exact : q11EdgeS000G006082F03U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082F03LogArgument := by
  have hBridge1 : q11EdgeS000G006082F03U = N3.frac (29532416296409394777309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532416296409394777309 : Int) * (29532416296409394777309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (872163612304427193601962809338615885701281481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082F03U * q11EdgeS000G006082F03U) = N3.frac (872163612304427193601962809338615885701281481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03U ^ 2) = (q11EdgeS000G006082F03U * q11EdgeS000G006082F03U) := pow_two q11EdgeS000G006082F03U
  have hBridge8 : (q11EdgeS000G006082F03U ^ 2) = N3.frac (872163612304427193601962809338615885701281481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872163612304427193601962809338615885701281481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082F03U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082F03LogArgument = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 = (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082F03U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082F03AtanArgument_exact : q11EdgeS000G006082F03U / q11EdgeS000G006082Y = q11EdgeS000G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G006082F03U = N3.frac (29532416296409394777309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532416296409394777309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (29532416296409394777309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082F03U / q11EdgeS000G006082Y) = N3.frac (29532416296409394777309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082F03AtanArgument = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29532416296409394777309 : Int) * 57083734550000000000 = (29532416296409394777309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082F03U / q11EdgeS000G006082Y) = q11EdgeS000G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082F03LogK : Int := 5
def q11EdgeS000G006082F03LogDown : Rat := ((599318717413 : Rat) / 549755813888)
def q11EdgeS000G006082F03LogUp : Rat := ((1198637434827 : Rat) / 1099511627776)
def q11EdgeS000G006082F03LogY : Rat := ((49562903525 : Rat) / 1149074531301)
theorem q11EdgeS000G006082F03LogK_exact : logRed q11EdgeS000G006082F03LogArgument = q11EdgeS000G006082F03LogK := by
  have hBridge1 : q11EdgeS000G006082F03LogArgument = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10695107666888437949805393751642524023723079 : Int) * 872166870857177368465665309338615885701281481 + (373098196549946751573835804828453850644446679 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082F03LogArgument.num = (872166870857177368465665309338615885701281481 : Int) ∧ q11EdgeS000G006082F03LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-10695107666888437949805393751642524023723079) (373098196549946751573835804828453850644446679) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872166870857177368465665309338615885701281481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872166870857177368465665309338615885701281481 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872166870857177368465665309338615885701281481 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872166870857177368465665309338615885701281481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (872166870857177368465665309338615885701281481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800039768495591959778250278911065984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800039768495591959778250278911065984799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872166870857177368465665309338615885701281481 : Int) * 3 ≤ (4 : Int) * 800039768495591959778250278911065984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583658461410835733716005187628416282096155557 rfl
  have hBridge42 : (q11EdgeS000G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800039768495591959778250278911065984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800039768495591959778250278911065984799999999 rfl
  have hInt45 : (2 : Int) * 800039768495591959778250278911065984800000000 ≤ (872166870857177368465665309338615885701281481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016421075580348185840495370193715687503844443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872166870857177368465665309338615885701281481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G006082F03LogDown_exact : rdn (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK) = q11EdgeS000G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogArgument = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872166870857177368465665309338615885701281481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK) = N3.frac (872166870857177368465665309338615885701281481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800039768495591959778250278911065984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198637434826 : Int) * 800039768495591959778250278911065984800000000 ≤ (872166870857177368465665309338615885701281481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132229057439713737136949856332457818674016256 rfl
  have hInt18 : (872166870857177368465665309338615885701281481 : Int) * 1099511627776 < ((1198637434826 : Int)+1) * 800039768495591959778250278911065984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667810711055878222641300422578608166125983743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK)) = N3.frac (1198637434826) 1099511627776 := root129_rdn_cert (1198637434826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F03LogDown = N3.frac (599318717413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198637434826 : Int) * 549755813888 = (599318717413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK)) = q11EdgeS000G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F03LogUp_exact : rup (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK) = q11EdgeS000G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogArgument = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872166870857177368465665309338615885701281481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (872166870857177368465665309338615885701281481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK) = N3.frac (872166870857177368465665309338615885701281481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800039768495591959778250278911065984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198637434827 : Int)-1) * 800039768495591959778250278911065984800000000 < (872166870857177368465665309338615885701281481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132229057439713737136949856332457818674016255 rfl
  have hInt18 : (872166870857177368465665309338615885701281481 : Int) * 1099511627776 ≤ (1198637434827 : Int) * 800039768495591959778250278911065984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 667810711055878222641300422578608166125983744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK)) = N3.frac (1198637434827) 1099511627776 := root129_rup_cert (1198637434827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F03LogUp = N3.frac (1198637434827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198637434827 : Int) * 1099511627776 = (1198637434827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082F03LogArgument / pow2z q11EdgeS000G006082F03LogK)) = q11EdgeS000G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F03LogY_exact : logCoordinate q11EdgeS000G006082F03LogDown = q11EdgeS000G006082F03LogY := by
  have hBridge1 : q11EdgeS000G006082F03LogDown = N3.frac (599318717413) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599318717413 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49562903525 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082F03LogDown - (1 : Rat)) = N3.frac (49562903525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599318717413 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1149074531301 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082F03LogDown + (1 : Rat)) = N3.frac (1149074531301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49562903525 : Int) * 549755813888 * (1149074531301 : Int) = (49562903525 : Int) * 549755813888 * (1149074531301 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082F03LogDown - (1 : Rat)) / (q11EdgeS000G006082F03LogDown + (1 : Rat))) = N3.frac (49562903525) (1149074531301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082F03LogDown = ((q11EdgeS000G006082F03LogDown - (1 : Rat)) / (q11EdgeS000G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082F03LogDown = N3.frac (49562903525) (1149074531301) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt23 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49562903525 : Int) * 1149074531301 = (49562903525 : Int) * 1149074531301 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082F03LogDown = q11EdgeS000G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082F03LogH0 : Rat := ((34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828 : Rat) / 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453)
def q11EdgeS000G006082F03LogH1 : Rat := ((8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551 : Rat) / 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653)
def q11EdgeS000G006082F03LogH2 : Rat := ((19720366883310291149662994677286102312161554635780070644755697021800389728 : Rat) / 98470787926955561413998207436693367738910099815791177480872493389086339265)
def q11EdgeS000G006082F03LogH3 : Rat := ((2133889379906760120752697453173906279406982176079 : Rat) / 14915609715764432662432239284932782361368905380053)
def q11EdgeS000G006082F03LogH4 : Rat := ((179582757975101200408756 : Rat) / 1613788340370082346253179)
def q11EdgeS000G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F03LogP1 : Rat := ((2456481405828457425625 : Rat) / 1320372278484612828752601)
def q11EdgeS000G006082F03LogP2 : Rat := ((6034300897180954547450307712323202406640625 : Rat) / 1743382953790647973531040955381753782497664265201)
def q11EdgeS000G006082F03LogP3 : Rat := ((14823147951098993152687032481010854896929307183839421592041015625 : Rat) / 2301914522967792344742815238779844960130365969719793759293123222082537801)
def q11EdgeS000G006082F03LogP4 : Rat := ((36412787317718872985023986331038782137999044242224934193942676695658291919097900390625 : Rat) / 3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401)
def q11EdgeS000G006082F03LogP5 : Rat := ((89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625 : Rat) / 4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001)
def q11EdgeS000G006082F03LogP6 : Rat := ((219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625 : Rat) / 5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601)
theorem q11EdgeS000G006082F03LogH6_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 6 0 = q11EdgeS000G006082F03LogH6 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082F03LogH5_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 5 1 = q11EdgeS000G006082F03LogH5 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320372278484612828752601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH6)) = q11EdgeS000G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 5 0 q11EdgeS000G006082F03LogH6 q11EdgeS000G006082F03LogH5 q11EdgeS000G006082F03LogH6_exact hBridge32
theorem q11EdgeS000G006082F03LogH4_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 4 2 = q11EdgeS000G006082F03LogH4 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH4 = N3.frac (179582757975101200408756) (1613788340370082346253179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14524095063330741116278611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (1 : Int) * (14524095063330741116278611 : Int) = (2456481405828457425625 : Int) * 1320372278484612828752601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH5) = N3.frac (2456481405828457425625) (14524095063330741116278611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14524095063330741116278611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1613788340370082346253179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14524095063330741116278611 + (2456481405828457425625 : Int) * 9) * (1613788340370082346253179 : Int) = (179582757975101200408756 : Int) * 9 * 14524095063330741116278611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH5)) = N3.frac (179582757975101200408756) (1613788340370082346253179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1613788340370082346253179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1613788340370082346253179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179582757975101200408756 : Int) * 1613788340370082346253179 = (179582757975101200408756 : Int) * 1613788340370082346253179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH5)) = q11EdgeS000G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 4 1 q11EdgeS000G006082F03LogH5 q11EdgeS000G006082F03LogH4 q11EdgeS000G006082F03LogH5_exact hBridge32
theorem q11EdgeS000G006082F03LogH3_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 3 3 = q11EdgeS000G006082F03LogH3 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH3 = N3.frac (2133889379906760120752697453173906279406982176079) (14915609715764432662432239284932782361368905380053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH4 = N3.frac (179582757975101200408756) (1613788340370082346253179) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1613788340370082346253179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2130801387966347523204605612133254623052700768579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (179582757975101200408756 : Int) * (2130801387966347523204605612133254623052700768579 : Int) = (441141705773228221155977291521665193468772500 : Int) * 1320372278484612828752601 * 1613788340370082346253179 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH4) = N3.frac (441141705773228221155977291521665193468772500) (2130801387966347523204605612133254623052700768579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2130801387966347523204605612133254623052700768579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14915609715764432662432239284932782361368905380053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2130801387966347523204605612133254623052700768579 + (441141705773228221155977291521665193468772500 : Int) * 7) * (14915609715764432662432239284932782361368905380053 : Int) = (2133889379906760120752697453173906279406982176079 : Int) * 7 * 2130801387966347523204605612133254623052700768579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH4)) = N3.frac (2133889379906760120752697453173906279406982176079) (14915609715764432662432239284932782361368905380053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14915609715764432662432239284932782361368905380053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14915609715764432662432239284932782361368905380053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2133889379906760120752697453173906279406982176079 : Int) * 14915609715764432662432239284932782361368905380053 = (2133889379906760120752697453173906279406982176079 : Int) * 14915609715764432662432239284932782361368905380053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH4)) = q11EdgeS000G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 3 2 q11EdgeS000G006082F03LogH4 q11EdgeS000G006082F03LogH3 q11EdgeS000G006082F03LogH4_exact hBridge32
theorem q11EdgeS000G006082F03LogH2_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 2 4 = q11EdgeS000G006082F03LogH2 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH2 = N3.frac (19720366883310291149662994677286102312161554635780070644755697021800389728) (98470787926955561413998207436693367738910099815791177480872493389086339265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH3 = N3.frac (2133889379906760120752697453173906279406982176079) (14915609715764432662432239284932782361368905380053) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14915609715764432662432239284932782361368905380053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19694157585391112282799641487338673547782019963158235496174498677817267853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (2133889379906760120752697453173906279406982176079 : Int) * (19694157585391112282799641487338673547782019963158235496174498677817267853 : Int) = (5241859583835773372670637989485752875906934524367029716239668796624375 : Int) * 1320372278484612828752601 * 14915609715764432662432239284932782361368905380053 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH3) = N3.frac (5241859583835773372670637989485752875906934524367029716239668796624375) (19694157585391112282799641487338673547782019963158235496174498677817267853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19694157585391112282799641487338673547782019963158235496174498677817267853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98470787926955561413998207436693367738910099815791177480872493389086339265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19694157585391112282799641487338673547782019963158235496174498677817267853 + (5241859583835773372670637989485752875906934524367029716239668796624375 : Int) * 5) * (98470787926955561413998207436693367738910099815791177480872493389086339265 : Int) = (19720366883310291149662994677286102312161554635780070644755697021800389728 : Int) * 5 * 19694157585391112282799641487338673547782019963158235496174498677817267853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH3)) = N3.frac (19720366883310291149662994677286102312161554635780070644755697021800389728) (98470787926955561413998207436693367738910099815791177480872493389086339265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98470787926955561413998207436693367738910099815791177480872493389086339265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98470787926955561413998207436693367738910099815791177480872493389086339265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19720366883310291149662994677286102312161554635780070644755697021800389728 : Int) * 98470787926955561413998207436693367738910099815791177480872493389086339265 = (19720366883310291149662994677286102312161554635780070644755697021800389728 : Int) * 98470787926955561413998207436693367738910099815791177480872493389086339265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH3)) = q11EdgeS000G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 2 3 q11EdgeS000G006082F03LogH3 q11EdgeS000G006082F03LogH2 q11EdgeS000G006082F03LogH3_exact hBridge32
theorem q11EdgeS000G006082F03LogH1_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 1 5 = q11EdgeS000G006082F03LogH1 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH1 = N3.frac (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551) (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH2 = N3.frac (19720366883310291149662994677286102312161554635780070644755697021800389728) (98470787926955561413998207436693367738910099815791177480872493389086339265) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98470787926955561413998207436693367738910099815791177480872493389086339265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (19720366883310291149662994677286102312161554635780070644755697021800389728 : Int) * (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) = (9688542912993403886962193405057262470284977260361802578216974468380295130063647643336114796000 : Int) * 1320372278484612828752601 * 98470787926955561413998207436693367738910099815791177480872493389086339265 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH2) = N3.frac (9688542912993403886962193405057262470284977260361802578216974468380295130063647643336114796000) (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 + (9688542912993403886962193405057262470284977260361802578216974468380295130063647643336114796000 : Int) * 3) * (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) = (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551 : Int) * 3 * 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH2)) = N3.frac (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551) (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551 : Int) * 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 = (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551 : Int) * 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH2)) = q11EdgeS000G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 1 4 q11EdgeS000G006082F03LogH2 q11EdgeS000G006082F03LogH1 q11EdgeS000G006082F03LogH2_exact hBridge32
theorem q11EdgeS000G006082F03LogH0_exact : hsum (q11EdgeS000G006082F03LogY ^ 2) 0 6 = q11EdgeS000G006082F03LogH0 := by
  have hBridge1 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt2 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge6 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge8 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F03LogH0 = N3.frac (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828) (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F03LogH1 = N3.frac (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551) (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653) := rfl
  have hInt19 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2456481405828457425625 : Int) * (8677561784198954691603570176930616950302252080916603918970632783242224362195893665943260077274551 : Int) * (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) = (21316269170812345516801027577864530065434256049284585207297455046146116292154279593650367803337394592162868087787769375 : Int) * 1320372278484612828752601 * 26003619723857883863149823950576679063495901310968726349177247426321532201197490054899771887435653 := rfl
  have hBridge23 : ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH1) = N3.frac (21316269170812345516801027577864530065434256049284585207297455046146116292154279593650367803337394592162868087787769375) (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 + (21316269170812345516801027577864530065434256049284585207297455046146116292154279593650367803337394592162868087787769375 : Int) * 1) * (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) = (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828 : Int) * 1 * 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH1)) = N3.frac (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828) (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828 : Int) * 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 = (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828 : Int) * 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F03LogY ^ 2) * q11EdgeS000G006082F03LogH1)) = q11EdgeS000G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 0 5 q11EdgeS000G006082F03LogH1 q11EdgeS000G006082F03LogH0 q11EdgeS000G006082F03LogH1_exact hBridge32
theorem q11EdgeS000G006082F03LogP0_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F03LogP0 := by
  have hBridge1 : q11EdgeS000G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082F03LogP1_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F03LogP1 := by
  have hBridge1 : q11EdgeS000G006082F03LogP1 = N3.frac (2456481405828457425625) (1320372278484612828752601) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2456481405828457425625 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP0 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2456481405828457425625 : Int) * 1320372278484612828752601 = (2456481405828457425625 : Int) * 1320372278484612828752601 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP0 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 0 q11EdgeS000G006082F03LogP0 q11EdgeS000G006082F03LogP1 q11EdgeS000G006082F03LogP0_exact hBridge19
theorem q11EdgeS000G006082F03LogP2_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F03LogP2 := by
  have hBridge1 : q11EdgeS000G006082F03LogP2 = N3.frac (6034300897180954547450307712323202406640625) (1743382953790647973531040955381753782497664265201) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP1 = N3.frac (2456481405828457425625) (1320372278484612828752601) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1743382953790647973531040955381753782497664265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2456481405828457425625 : Int) * (2456481405828457425625 : Int) * (1743382953790647973531040955381753782497664265201 : Int) = (6034300897180954547450307712323202406640625 : Int) * 1320372278484612828752601 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP1 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (6034300897180954547450307712323202406640625) (1743382953790647973531040955381753782497664265201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1743382953790647973531040955381753782497664265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1743382953790647973531040955381753782497664265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6034300897180954547450307712323202406640625 : Int) * 1743382953790647973531040955381753782497664265201 = (6034300897180954547450307712323202406640625 : Int) * 1743382953790647973531040955381753782497664265201 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP1 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 1 q11EdgeS000G006082F03LogP1 q11EdgeS000G006082F03LogP2 q11EdgeS000G006082F03LogP1_exact hBridge19
theorem q11EdgeS000G006082F03LogP3_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F03LogP3 := by
  have hBridge1 : q11EdgeS000G006082F03LogP3 = N3.frac (14823147951098993152687032481010854896929307183839421592041015625) (2301914522967792344742815238779844960130365969719793759293123222082537801) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP2 = N3.frac (6034300897180954547450307712323202406640625) (1743382953790647973531040955381753782497664265201) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (1743382953790647973531040955381753782497664265201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2301914522967792344742815238779844960130365969719793759293123222082537801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6034300897180954547450307712323202406640625 : Int) * (2456481405828457425625 : Int) * (2301914522967792344742815238779844960130365969719793759293123222082537801 : Int) = (14823147951098993152687032481010854896929307183839421592041015625 : Int) * 1743382953790647973531040955381753782497664265201 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP2 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (14823147951098993152687032481010854896929307183839421592041015625) (2301914522967792344742815238779844960130365969719793759293123222082537801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2301914522967792344742815238779844960130365969719793759293123222082537801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2301914522967792344742815238779844960130365969719793759293123222082537801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14823147951098993152687032481010854896929307183839421592041015625 : Int) * 2301914522967792344742815238779844960130365969719793759293123222082537801 = (14823147951098993152687032481010854896929307183839421592041015625 : Int) * 2301914522967792344742815238779844960130365969719793759293123222082537801 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP2 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 2 q11EdgeS000G006082F03LogP2 q11EdgeS000G006082F03LogP3 q11EdgeS000G006082F03LogP2_exact hBridge19
theorem q11EdgeS000G006082F03LogP4_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F03LogP4 := by
  have hBridge1 : q11EdgeS000G006082F03LogP4 = N3.frac (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625) (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP3 = N3.frac (14823147951098993152687032481010854896929307183839421592041015625) (2301914522967792344742815238779844960130365969719793759293123222082537801) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (2301914522967792344742815238779844960130365969719793759293123222082537801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14823147951098993152687032481010854896929307183839421592041015625 : Int) * (2456481405828457425625 : Int) * (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 : Int) = (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625 : Int) * 2301914522967792344742815238779844960130365969719793759293123222082537801 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP3 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625) (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625 : Int) * 3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 = (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625 : Int) * 3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP3 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 3 q11EdgeS000G006082F03LogP3 q11EdgeS000G006082F03LogP4 q11EdgeS000G006082F03LogP3_exact hBridge19
theorem q11EdgeS000G006082F03LogP5_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F03LogP5 := by
  have hBridge1 : q11EdgeS000G006082F03LogP5 = N3.frac (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625) (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP4 = N3.frac (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625) (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36412787317718872985023986331038782137999044242224934193942676695658291919097900390625 : Int) * (2456481405828457425625 : Int) * (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 : Int) = (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625 : Int) * 3039384123567804607381148253963507942486533919463877105747989958920698568971135201222051259570401 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP4 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625) (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625 : Int) * 4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 = (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625 : Int) * 4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP4 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 4 q11EdgeS000G006082F03LogP4 q11EdgeS000G006082F03LogP5 q11EdgeS000G006082F03LogP4_exact hBridge19
theorem q11EdgeS000G006082F03LogP6_exact : (q11EdgeS000G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F03LogP6 := by
  have hBridge1 : q11EdgeS000G006082F03LogP6 = N3.frac (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625) (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601) := rfl
  have hBridge2 : q11EdgeS000G006082F03LogP5 = N3.frac (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625) (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001) := rfl
  have hBridge3 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hInt4 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge8 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge10 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge9.trans hBridge8
  have hInt11 : (4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89447334980362682546336292361820273550528374570879788356392996843310222737432506822093136158084869384765625 : Int) * (2456481405828457425625 : Int) * (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 : Int) = (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625 : Int) * 4013118540425180194694681105657180755452215125456838548481142038364671033834964454201879749372552310179769093707971363001 * 1320372278484612828752601 := rfl
  have hBridge15 : (q11EdgeS000G006082F03LogP5 * (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625) (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625 : Int) * 5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 = (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625 : Int) * 5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 := rfl
  have hBridge19 : (q11EdgeS000G006082F03LogP5 * (q11EdgeS000G006082F03LogY ^ 2)) = q11EdgeS000G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03LogY ^ 2) 5 q11EdgeS000G006082F03LogP5 q11EdgeS000G006082F03LogP6 q11EdgeS000G006082F03LogP5_exact hBridge19
def q11EdgeS000G006082F03LogPositive : QI := ⟨((3905526035595 : Rat) / 1099511627776), ((3905526035597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F03LogPositive_exact : logPos q11EdgeS000G006082F03LogArgument q11EdgeS000G006082F03LogK = q11EdgeS000G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082F03LogArgument q11EdgeS000G006082F03LogK q11EdgeS000G006082F03LogDown q11EdgeS000G006082F03LogUp q11EdgeS000G006082F03LogY q11EdgeS000G006082F03LogH0 q11EdgeS000G006082F03LogP6 q11EdgeS000G006082F03LogPositive
    q11EdgeS000G006082F03LogDown_exact q11EdgeS000G006082F03LogUp_exact q11EdgeS000G006082F03LogY_exact q11EdgeS000G006082F03LogH0_exact q11EdgeS000G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03LogDown = N3.frac (599318717413) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082F03LogUp = N3.frac (1198637434827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F03LogY = N3.frac (49562903525) (1149074531301) := rfl
  have hBridge7 : q11EdgeS000G006082F03LogH0 = N3.frac (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828) (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453) := rfl
  have hBridge8 : q11EdgeS000G006082F03LogP6 = N3.frac (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625) (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599318717413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599318717412 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1149074531301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1149074531300 rfl
  have hInt15 : (0 : Int) * 1149074531301 ≤ (49562903525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49562903525 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49562903525 : Int) * (34355774892808465122349072709311522104489941440513347722212623783277220516880183498876399334657396048352409558700431652828 : Int) * (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) = (1702771956538883173162314412064817339235739936949062579630802772107689388808283168739107926122998709272206710159157318384970457418700 : Int) * 1149074531301 * 34334458623637652776832271681733657574424507184464063137005326328231074400588029219282748966854058653760246690612643883453 := rfl
  have hBridge21 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0) = N3.frac (1702771956538883173162314412064817339235739936949062579630802772107689388808283168739107926122998709272206710159157318384970457418700) (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1702771956538883173162314412064817339235739936949062579630802772107689388808283168739107926122998709272206710159157318384970457418700 : Int) * (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) = (3405543913077766346324628824129634678471479873898125159261605544215378777616566337478215852245997418544413420318314636769940914837400 : Int) * 1 * 39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) = N3.frac (3405543913077766346324628824129634678471479873898125159261605544215378777616566337478215852245997418544413420318314636769940914837400) (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6088728158474654582009941557961169649555619550318718794589683172395947680843737329919214752930523464276556781015500336201033253817597388683124664583426726901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49562903525 : Int) * (219725715180170278697841430974611918474467254922845070143321693170897452976498689083306107074490151511040142016470432281494140625 : Int) * (6088728158474654582009941557961169649555619550318718794589683172395947680843737329919214752930523464276556781015500336201033253817597388683124664583426726901 : Int) = (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 1149074531301 * 5298810471050038990224455529163241488012307064551075989482364829789927583972330796655298230726583475922377009644872945406816694338642132593915601 := rfl
  have hBridge31 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) = N3.frac (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125) (6088728158474654582009941557961169649555619550318718794589683172395947680843737329919214752930523464276556781015500336201033253817597388683124664583426726901) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1149074531301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49562903525 : Int) * (49562903525 : Int) * (1320372278484612828752601 : Int) = (2456481405828457425625 : Int) * 1149074531301 * 1149074531301 := rfl
  have hBridge36 : (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) = N3.frac (2456481405828457425625) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082F03LogY ^ 2) = (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogY) := pow_two q11EdgeS000G006082F03LogY
  have hBridge38 : (q11EdgeS000G006082F03LogY ^ 2) = N3.frac (2456481405828457425625) (1320372278484612828752601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320372278484612828752601 - (2456481405828457425625 : Int) * 1) * (1320372278484612828752601 : Int) = (1317915797078784371326976 : Int) * 1 * 1320372278484612828752601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2)) = N3.frac (1317915797078784371326976) (1320372278484612828752601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6088728158474654582009941557961169649555619550318718794589683172395947680843737329919214752930523464276556781015500336201033253817597388683124664583426726901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320372278484612828752601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6077400408149872648749971932226957542519164145102896770526425990475748246059145988661731537715970285827466745223792102872853844040098470855698387917420363776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317915797078784371326976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 1320372278484612828752601 * (6077400408149872648749971932226957542519164145102896770526425990475748246059145988661731537715970285827466745223792102872853844040098470855698387917420363776 : Int) = (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 6088728158474654582009941557961169649555619550318718794589683172395947680843737329919214752930523464276556781015500336201033253817597388683124664583426726901 * (1317915797078784371326976 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))) = N3.frac (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125) (6077400408149872648749971932226957542519164145102896770526425990475748246059145988661731537715970285827466745223792102872853844040098470855698387917420363776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6077400408149872648749971932226957542519164145102896770526425990475748246059145988661731537715970285827466745223792102872853844040098470855698387917420363776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * (3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 : Int) = (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 1 * 6077400408149872648749971932226957542519164145102896770526425990475748246059145988661731537715970285827466745223792102872853844040098470855698387917420363776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2)))) = N3.frac (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125) (3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G006082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198637434827 : Int) * 549755813888 - (599318717413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198637434826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599318717413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198637434826 : Int) = (1 : Int) * 1099511627776 * (599318717413 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) / q11EdgeS000G006082F03LogDown) = N3.frac (1) (1198637434826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3405543913077766346324628824129634678471479873898125159261605544215378777616566337478215852245997418544413420318314636769940914837400 : Int) * 3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 - (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353) * (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) = (20196990543108089732266172173977546664906982267525498521808258987899927715364753584033433474667449093610157624902527692980822163537879762862168402780050020175 : Int) * 39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 * 3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) = N3.frac (20196990543108089732266172173977546664906982267525498521808258987899927715364753584033433474667449093610157624902527692980822163537879762862168402780050020175) (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((20196990543108089732266172173977546664906982267525498521808258987899927715364753584033433474667449093610157624902527692980822163537879762862168402780050020175 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) * (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Int) = (79260786530148984973912474744487067190092011667377787342877743942879409567763096685818011386539673357549997596251737050079330929768526597682886676651492436105884920826839071 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogK : Rat) * L2.lo)) = N3.frac (79260786530148984973912474744487067190092011667377787342877743942879409567763096685818011386539673357549997596251737050079330929768526597682886676651492436105884920826839071) (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3405543913077766346324628824129634678471479873898125159261605544215378777616566337478215852245997418544413420318314636769940914837400 : Int) * 3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 + (10890244423436407516173477469142637239665185731512551530035311001668841799542428619324871272976275367904315531164622996182739734649658203125 : Int) * 39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353) * (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) = (20196990543108091409363813383184304155622512515491633430246861640832863340802647841035070604201456469640333663248934350245413962889821175004087538827413301425 : Int) * 39452851950430013424194323734179197620448269117795950498032467099352677101279349193938617720482669432039118507241860126923180444462353 * 3038700204074936324374985966113478771259582072551448385263212995237874123029572994330865768857985142913733372611896051436426922020049235427849193958710181888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) = N3.frac (20196990543108091409363813383184304155622512515491633430246861640832863340802647841035070604201456469640333663248934350245413962889821175004087538827413301425) (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198637434826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20196990543108091409363813383184304155622512515491633430246861640832863340802647841035070604201456469640333663248934350245413962889821175004087538827413301425 : Int) * 1198637434826 + (1 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) * (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) = (20196990543303296321971716165538710601738893476854848410149154557429670921838326763054960007200902603511472506245220068931039454815078547422577516932228327601 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 * 1198637434826 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) / q11EdgeS000G006082F03LogDown)) = N3.frac (20196990543303296321971716165538710601738893476854848410149154557429670921838326763054960007200902603511472506245220068931039454815078547422577516932228327601) (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20196990543303296321971716165538710601738893476854848410149154557429670921838326763054960007200902603511472506245220068931039454815078547422577516932228327601 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376) * (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Int) = (79260786530167601325123588061035416038598584467659601843235928248782086229712245834967725672380646173322883701059878439541993115411987707260393073815827425945984440525373409 : Int) * 233979915713770096976873919390737865386987819586461525665267400633316307473277120563476664202064856004357469691115995960604872995543791127944387934820684005376 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) / q11EdgeS000G006082F03LogDown)) + ((q11EdgeS000G006082F03LogK : Rat) * L2.hi)) = N3.frac (79260786530167601325123588061035416038598584467659601843235928248782086229712245834967725672380646173322883701059878439541993115411987707260393073815827425945984440525373409) (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905526035595 : Int) * 22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 ≤ (79260786530148984973912474744487067190092011667377787342877743942879409567763096685818011386539673357549997596251737050079330929768526597682886676651492436105884920826839071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15450059570413807142700275467638428257258696652399745221338232573413246025116517166315794881024170042951357795241122815884709533803448500758365520699731991250710784005636096 rfl
  have hInt114 : (79260786530148984973912474744487067190092011667377787342877743942879409567763096685818011386539673357549997596251737050079330929768526597682886676651492436105884920826839071 : Int) * 1099511627776 < ((3905526035595 : Int)+1) * 22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6864004046698361834739025011367181768813597543391644784275800232345831759734282447968402373353658174016937272652477262755739322125334069884524258850885608749289215994363903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogK : Rat) * L2.lo))) = N3.frac (3905526035595) 1099511627776 := root129_rdn_cert (3905526035595 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905526035597 : Int)-1) * 22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 < (79260786530167601325123588061035416038598584467659601843235928248782086229712245834967725672380646173322883701059878439541993115411987707260393073815827425945984440525373409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13604890576682549864525975215189904504090815276315716442592941382769230160073478302360967372458510449034742032597596448488083239989828311326590992789359252821977559816208383 rfl
  have hInt118 : (79260786530167601325123588061035416038598584467659601843235928248782086229712245834967725672380646173322883701059878439541993115411987707260393073815827425945984440525373409 : Int) * 1099511627776 ≤ (3905526035597 : Int) * 22314063617112168977439300479005610026072294195791390005614032805759077784850799614284197254377828216968295067893600078640448855928782570642889779550617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8709173040429619112913325263815705521981478919475673563021091422989847624777321311923229881919317767933553035296003630152365615938954259316298786761258347178022440183791616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) / q11EdgeS000G006082F03LogDown)) + ((q11EdgeS000G006082F03LogK : Rat) * L2.hi))) = N3.frac (3905526035597) 1099511627776 := root129_rup_cert (3905526035597 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082F03LogPositive.lo = N3.frac (3905526035595) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G006082F03LogPositive.hi = N3.frac (3905526035597) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905526035595 : Int) * 1099511627776 = (3905526035595 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogK : Rat) * L2.lo))) = q11EdgeS000G006082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905526035597 : Int) * 1099511627776 = (3905526035597 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082F03LogY * q11EdgeS000G006082F03LogP6) / ((1 : Rat) - (q11EdgeS000G006082F03LogY ^ 2))))) + ((q11EdgeS000G006082F03LogUp - q11EdgeS000G006082F03LogDown) / q11EdgeS000G006082F03LogDown)) + ((q11EdgeS000G006082F03LogK : Rat) * L2.hi))) = q11EdgeS000G006082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082F03LogValue : QI := ⟨((3905526035595 : Rat) / 1099511627776), ((3905526035597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F03LogValue_exact : logI q11EdgeS000G006082F03LogArgument = q11EdgeS000G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082F03LogArgument q11EdgeS000G006082F03LogK q11EdgeS000G006082F03LogPositive q11EdgeS000G006082F03LogValue q11EdgeS000G006082F03LogK_exact q11EdgeS000G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03LogArgument = N3.frac (872166870857177368465665309338615885701281481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (872166870857177368465665309338615885701281481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872166870857177368465665309338615885701281480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F03LogPositive.lo = N3.frac (3905526035595) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G006082F03LogPositive.hi = N3.frac (3905526035597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082F03LogValue.lo = N3.frac (3905526035595) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G006082F03LogValue.hi = N3.frac (3905526035597) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905526035595 : Int) * 1099511627776 = (3905526035595 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G006082F03LogPositive.lo = q11EdgeS000G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905526035597 : Int) * 1099511627776 = (3905526035597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082F03LogPositive.hi = q11EdgeS000G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082F03AtanMagnitude : Rat := ((29532416296409394777309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082F03AtanReduced : Rat := ((57083734550000000000 : Rat) / 29532416296409394777309)
def q11EdgeS000G006082F03AtanRatio : Rat := ((57083734550000000000 : Rat) / 29532416296409394777309)
def q11EdgeS000G006082F03AtanDown : Rat := ((2125265649 : Rat) / 1099511627776)
def q11EdgeS000G006082F03AtanUp : Rat := ((1062632825 : Rat) / 549755813888)
def q11EdgeS000G006082F03AtanIndex : Nat := 0
theorem q11EdgeS000G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082F03AtanArgument = q11EdgeS000G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082F03AtanArgument = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (29532416296409394777309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532416296409394777309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082F03AtanMagnitude = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29532416296409394777309 : Int) * 57083734550000000000 = (29532416296409394777309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082F03AtanArgument = q11EdgeS000G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082F03AtanMagnitude = q11EdgeS000G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G006082F03AtanMagnitude = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (29532416296409394777309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29475332561859394777308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (29532416296409394777309 : Int) = (57083734550000000000 : Int) * 1 * (29532416296409394777309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082F03AtanMagnitude) = N3.frac (57083734550000000000) (29532416296409394777309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082F03AtanReduced = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hInt14 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 29532416296409394777309 = (57083734550000000000 : Int) * 29532416296409394777309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082F03AtanMagnitude) = q11EdgeS000G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082F03AtanIndex_exact : atIdx q11EdgeS000G006082F03AtanReduced = q11EdgeS000G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G006082F03AtanReduced = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29532416296409394777309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29532416296409394777308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 29532416296409394777309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29075746420009394777308 rfl
  have hBridge13 : q11EdgeS000G006082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082F03AtanIndex]
theorem q11EdgeS000G006082F03AtanRatio_exact : (q11EdgeS000G006082F03AtanReduced - (q11EdgeS000G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082F03AtanReduced * ((q11EdgeS000G006082F03AtanIndex : Rat) / 4)) = q11EdgeS000G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G006082F03AtanReduced = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 29532416296409394777309) * (29532416296409394777309 : Int) = (57083734550000000000 : Int) * 29532416296409394777309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082F03AtanReduced - ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (29532416296409394777309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29532416296409394777309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082F03AtanReduced * ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082F03AtanReduced * ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (29532416296409394777309 : Int) = (57083734550000000000 : Int) * 29532416296409394777309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F03AtanReduced - ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F03AtanReduced * ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (29532416296409394777309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082F03AtanRatio = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hInt35 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29532416296409394777309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 29532416296409394777309 = (57083734550000000000 : Int) * 29532416296409394777309 := rfl
  have hBridge38 : ((q11EdgeS000G006082F03AtanReduced - ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F03AtanReduced * ((q11EdgeS000G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082F03AtanDown_exact : rdn q11EdgeS000G006082F03AtanRatio = q11EdgeS000G006082F03AtanDown := by
  have hBridge1 : q11EdgeS000G006082F03AtanRatio = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hInt2 : 0 < (29532416296409394777309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2125265649 : Int) * 29532416296409394777309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7876902099705177641459 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((2125265649 : Int)+1) * 29532416296409394777309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21655514196704217135849 rfl
  have hBridge5 : (rdn q11EdgeS000G006082F03AtanRatio) = N3.frac (2125265649) 1099511627776 := root129_rdn_cert (2125265649 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2125265649 : Int) * 1099511627776 = (2125265649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082F03AtanRatio) = q11EdgeS000G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082F03AtanUp_exact : rup q11EdgeS000G006082F03AtanRatio = q11EdgeS000G006082F03AtanUp := by
  have hBridge1 : q11EdgeS000G006082F03AtanRatio = N3.frac (57083734550000000000) (29532416296409394777309) := rfl
  have hInt2 : 0 < (29532416296409394777309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2125265650 : Int)-1) * 29532416296409394777309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7876902099705177641458 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (2125265650 : Int) * 29532416296409394777309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21655514196704217135850 rfl
  have hBridge5 : (rup q11EdgeS000G006082F03AtanRatio) = N3.frac (2125265650) 1099511627776 := root129_rup_cert (2125265650 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F03AtanUp = N3.frac (1062632825) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2125265650 : Int) * 549755813888 = (1062632825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082F03AtanRatio) = q11EdgeS000G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082F03AtanH0 : Rat := ((994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G006082F03AtanH1 : Rat := ((822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G006082F03AtanH2 : Rat := ((136046860920599145762645661558909033520422082363703218131591776339384711677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G006082F03AtanH3 : Rat := ((16076471293850710844011840235783825068928207494215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G006082F03AtanH4 : Rat := ((13298143364974211547247127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F03AtanP1 : Rat := ((4516754078819391201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082F03AtanP2 : Rat := ((20401067408531607181859537296276222401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082F03AtanP3 : Rat := ((92146604429754483856116823961352833422651767978898493601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082F03AtanP4 : Rat := ((416203551407450546367669276533847200340615546355539161689376634206814204801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082F03AtanP5 : Rat := ((1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082F03AtanP6 : Rat := ((8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082F03AtanH6_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 6 0 = q11EdgeS000G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082F03AtanH5_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 5 1 = q11EdgeS000G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4516754078819391201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH6)) = q11EdgeS000G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 5 0 q11EdgeS000G006082F03AtanH6 q11EdgeS000G006082F03AtanH5 q11EdgeS000G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_633eb1784a21bf77 : q11EdgeS000G006082F03AtanH4 = N3.frac (13298143364974211547247127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanH4_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 4 2 = q11EdgeS000G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH4 = N3.frac (13298143364974211547247127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_633eb1784a21bf77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4516754078819391201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4516754078819391201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH5) = N3.frac (-4516754078819391201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4516754078819391201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298143364974211547247127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH5)) = N3.frac (13298143364974211547247127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298143364974211547247127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298143364974211547247127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH5)) = q11EdgeS000G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 4 1 q11EdgeS000G006082F03AtanH5 q11EdgeS000G006082F03AtanH4 q11EdgeS000G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42ed9704b30b69cc : q11EdgeS000G006082F03AtanH3 = N3.frac (16076471293850710844011840235783825068928207494215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanH3_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 3 3 = q11EdgeS000G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH3 = N3.frac (16076471293850710844011840235783825068928207494215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42ed9704b30b69cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH4 = N3.frac (13298143364974211547247127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_633eb1784a21bf77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4516754078819391201 : Int) * (13298143364974211547247127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6673827031608032670417727898306755292925503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH4) = N3.frac (-6673827031608032670417727898306755292925503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6673827031608032670417727898306755292925503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076471293850710844011840235783825068928207494215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH4)) = N3.frac (16076471293850710844011840235783825068928207494215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076471293850710844011840235783825068928207494215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076471293850710844011840235783825068928207494215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH4)) = q11EdgeS000G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 3 2 q11EdgeS000G006082F03AtanH4 q11EdgeS000G006082F03AtanH3 q11EdgeS000G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ecf4d013e8f8a53 : q11EdgeS000G006082F03AtanH2 = N3.frac (136046860920599145762645661558909033520422082363703218131591776339384711677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanH2_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 2 4 = q11EdgeS000G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH2 = N3.frac (136046860920599145762645661558909033520422082363703218131591776339384711677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ecf4d013e8f8a53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH3 = N3.frac (16076471293850710844011840235783825068928207494215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42ed9704b30b69cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4516754078819391201 : Int) * (16076471293850710844011840235783825068928207494215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-72613467289523053649199659138439658835539143888328754380232029402215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH3) = N3.frac (-72613467289523053649199659138439658835539143888328754380232029402215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-72613467289523053649199659138439658835539143888328754380232029402215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046860920599145762645661558909033520422082363703218131591776339384711677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH3)) = N3.frac (136046860920599145762645661558909033520422082363703218131591776339384711677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046860920599145762645661558909033520422082363703218131591776339384711677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046860920599145762645661558909033520422082363703218131591776339384711677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH3)) = q11EdgeS000G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 2 3 q11EdgeS000G006082F03AtanH3 q11EdgeS000G006082F03AtanH2 q11EdgeS000G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77da9ce47b12ee2b : q11EdgeS000G006082F03AtanH1 = N3.frac (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanH1_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 1 5 = q11EdgeS000G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH1 = N3.frac (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77da9ce47b12ee2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH2 = N3.frac (136046860920599145762645661558909033520422082363703218131591776339384711677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ecf4d013e8f8a53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4516754078819391201 : Int) * (136046860920599145762645661558909033520422082363703218131591776339384711677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-614490213973690626588755911601238503946599142023556297772506395124589770134395791308055754077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH2) = N3.frac (-614490213973690626588755911601238503946599142023556297772506395124589770134395791308055754077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-614490213973690626588755911601238503946599142023556297772506395124589770134395791308055754077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH2)) = N3.frac (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH2)) = q11EdgeS000G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 1 4 q11EdgeS000G006082F03AtanH2 q11EdgeS000G006082F03AtanH1 q11EdgeS000G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_85f667c00eb76a26 : q11EdgeS000G006082F03AtanH0 = N3.frac (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanH0_exact : hsum (-q11EdgeS000G006082F03AtanDown ^ 2) 0 6 = q11EdgeS000G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge8 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (-4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F03AtanH0 = N3.frac (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85f667c00eb76a26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F03AtanH1 = N3.frac (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77da9ce47b12ee2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4516754078819391201 : Int) * (822353165358908460650203590607542760406529401309885245760717701492369220656236208571466479303319529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1238122337954962357026699066342697607209331797767228033294290578372833333109509546415125723304877164785125964718021443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH1) = N3.frac (-1238122337954962357026699066342697607209331797767228033294290578372833333109509546415125723304877164785125964718021443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1238122337954962357026699066342697607209331797767228033294290578372833333109509546415125723304877164785125964718021443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH1)) = N3.frac (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F03AtanDown ^ 2)) * q11EdgeS000G006082F03AtanH1)) = q11EdgeS000G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F03AtanDown ^ 2) 0 5 q11EdgeS000G006082F03AtanH1 q11EdgeS000G006082F03AtanH0 q11EdgeS000G006082F03AtanH1_exact hBridge33
theorem q11EdgeS000G006082F03AtanP0_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ea0908eb416e2ca : q11EdgeS000G006082F03AtanP1 = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP1_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP1 = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ea0908eb416e2ca
  have hBridge2 : q11EdgeS000G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP0 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4516754078819391201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4516754078819391201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP0 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 0 q11EdgeS000G006082F03AtanP0 q11EdgeS000G006082F03AtanP1 q11EdgeS000G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dc039f4097e0125 : q11EdgeS000G006082F03AtanP2 = N3.frac (20401067408531607181859537296276222401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP2_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP2 = N3.frac (20401067408531607181859537296276222401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dc039f4097e0125
  have hBridge2 : q11EdgeS000G006082F03AtanP1 = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ea0908eb416e2ca
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4516754078819391201 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20401067408531607181859537296276222401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP1 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (20401067408531607181859537296276222401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20401067408531607181859537296276222401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20401067408531607181859537296276222401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP1 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 1 q11EdgeS000G006082F03AtanP1 q11EdgeS000G006082F03AtanP2 q11EdgeS000G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_088b61d84cb99a52 : q11EdgeS000G006082F03AtanP3 = N3.frac (92146604429754483856116823961352833422651767978898493601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP3_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP3 = N3.frac (92146604429754483856116823961352833422651767978898493601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_088b61d84cb99a52
  have hBridge2 : q11EdgeS000G006082F03AtanP2 = N3.frac (20401067408531607181859537296276222401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dc039f4097e0125
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20401067408531607181859537296276222401 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (92146604429754483856116823961352833422651767978898493601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP2 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (92146604429754483856116823961352833422651767978898493601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92146604429754483856116823961352833422651767978898493601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (92146604429754483856116823961352833422651767978898493601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP2 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 2 q11EdgeS000G006082F03AtanP2 q11EdgeS000G006082F03AtanP3 q11EdgeS000G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_011253a829ab500a : q11EdgeS000G006082F03AtanP4 = N3.frac (416203551407450546367669276533847200340615546355539161689376634206814204801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP4_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP4 = N3.frac (416203551407450546367669276533847200340615546355539161689376634206814204801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011253a829ab500a
  have hBridge2 : q11EdgeS000G006082F03AtanP3 = N3.frac (92146604429754483856116823961352833422651767978898493601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_088b61d84cb99a52
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92146604429754483856116823961352833422651767978898493601 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (416203551407450546367669276533847200340615546355539161689376634206814204801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP3 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (416203551407450546367669276533847200340615546355539161689376634206814204801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416203551407450546367669276533847200340615546355539161689376634206814204801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (416203551407450546367669276533847200340615546355539161689376634206814204801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP3 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 3 q11EdgeS000G006082F03AtanP3 q11EdgeS000G006082F03AtanP4 q11EdgeS000G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8a1554c06a5ee77 : q11EdgeS000G006082F03AtanP5 = N3.frac (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP5_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP5 = N3.frac (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8a1554c06a5ee77
  have hBridge2 : q11EdgeS000G006082F03AtanP4 = N3.frac (416203551407450546367669276533847200340615546355539161689376634206814204801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011253a829ab500a
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (416203551407450546367669276533847200340615546355539161689376634206814204801 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP4 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP4 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 4 q11EdgeS000G006082F03AtanP4 q11EdgeS000G006082F03AtanP5 q11EdgeS000G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4c996c5593ec4fe : q11EdgeS000G006082F03AtanP6 = N3.frac (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanP6_exact : (q11EdgeS000G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G006082F03AtanP6 = N3.frac (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f4c996c5593ec4fe
  have hBridge2 : q11EdgeS000G006082F03AtanP5 = N3.frac (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8a1554c06a5ee77
  have hBridge3 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2125265649 : Int) * (2125265649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4516754078819391201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F03AtanDown ^ 2) = (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanDown) := pow_two q11EdgeS000G006082F03AtanDown
  have hBridge10 : (q11EdgeS000G006082F03AtanDown ^ 2) = N3.frac (4516754078819391201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1879889088438718422737714435675874763237228432669164128056729688530733864167303102133751356001 : Int) * (4516754078819391201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F03AtanP5 * (q11EdgeS000G006082F03AtanDown ^ 2)) = N3.frac (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F03AtanP5 * (q11EdgeS000G006082F03AtanDown ^ 2)) = q11EdgeS000G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F03AtanDown ^ 2) 5 q11EdgeS000G006082F03AtanP5 q11EdgeS000G006082F03AtanP6 q11EdgeS000G006082F03AtanP5_exact hBridge19
def q11EdgeS000G006082F03AtanSeries : QI := ⟨((2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Rat) / (385 * 2 ^ 520)), ((2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G006082F03AtanShifted : QI := ⟨((2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Rat) / (385 * 2 ^ 520)), ((2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G006082F03AtanPositive : QI := ⟨((39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Rat) / (7343292236328125 * 2 ^ 520)), ((39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G006082F03AtanValue : QI := ⟨((1724983563175 : Rat) / 1099511627776), ((1724983563177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f50d771eb8c23c1b : q11EdgeS000G006082F03AtanSeries.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efa57d7341f43f93 : q11EdgeS000G006082F03AtanSeries.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanSeries_exact : atser q11EdgeS000G006082F03AtanRatio = q11EdgeS000G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082F03AtanRatio q11EdgeS000G006082F03AtanDown q11EdgeS000G006082F03AtanUp q11EdgeS000G006082F03AtanH0 q11EdgeS000G006082F03AtanP6 q11EdgeS000G006082F03AtanSeries
    q11EdgeS000G006082F03AtanDown_exact q11EdgeS000G006082F03AtanUp_exact q11EdgeS000G006082F03AtanH0_exact q11EdgeS000G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03AtanDown = N3.frac (2125265649) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082F03AtanUp = N3.frac (1062632825) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082F03AtanH0 = N3.frac (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_85f667c00eb76a26
  have hBridge7 : q11EdgeS000G006082F03AtanP6 = N3.frac (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f4c996c5593ec4fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2125265649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2125265649 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2125265649 : Int) * (994164964941121852055171854522093228919329520907453285211770557977570961643150750422867045887129760225657936083543066928317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (2112864649428655579696116795207430050997744422896237775132775657339294477240084886002291556718023610613197299982591674354860065482733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) = N3.frac (2112864649428655579696116795207430050997744422896237775132775657339294477240084886002291556718023610613197299982591674354860065482733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2125265649 : Int) * (8490996707933648666916896305046357562512528273650538753607682066569383544927918307196089292443946708307037947201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18045623629143469283033122454810049080179246472130761843385681518593242123141152959362078080367835197151570694125760998449 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) = N3.frac (18045623629143469283033122454810049080179246472130761843385681518593242123141152959362078080367835197151570694125760998449) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18045623629143469283033122454810049080179246472130761843385681518593242123141152959362078080367835197151570694125760998449 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1388124894549497637156394034985388390783018959394673987952744732199480163318550227643236775412910399780890053394289307573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat)) = N3.frac (1388124894549497637156394034985388390783018959394673987952744732199480163318550227643236775412910399780890053394289307573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((2112864649428655579696116795207430050997744422896237775132775657339294477240084886002291556718023610613197299982591674354860065482733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1388124894549497637156394034985388390783018959394673987952744732199480163318550227643236775412910399780890053394289307573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) - ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat))) = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((2112864649428655579696116795207430050997744422896237775132775657339294477240084886002291556718023610613197299982591674354860065482733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1388124894549497637156394034985388390783018959394673987952744732199480163318550227643236775412910399780890053394289307573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (2554296628045313584497236225319843903209099210039030563734036591687329637931866432275396107821810348392086760792475099543904786965121821188453313456259874613 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) + ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat))) = N3.frac (2554296628045313584497236225319843903209099210039030563734036591687329637931866432275396107821810348392086760792475099543904786965121821188453313456259874613) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1062632825 : Int) * 1099511627776 - (2125265649 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082F03AtanUp - q11EdgeS000G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((2554296628045313584497236225319843903209099210039030563734036591687329637931866432275396107821810348392086760792475099543904786965121821188453313456259874613 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) + ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F03AtanUp - q11EdgeS000G006082F03AtanDown)) = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082F03AtanSeries.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50d771eb8c23c1b
  have hBridge52 : q11EdgeS000G006082F03AtanSeries.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa57d7341f43f93
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) - ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat))) = q11EdgeS000G006082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanH0) + ((q11EdgeS000G006082F03AtanDown * q11EdgeS000G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F03AtanUp - q11EdgeS000G006082F03AtanDown)) = q11EdgeS000G006082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed52f53f4c0fc9d7 : q11EdgeS000G006082F03AtanShifted.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a8c74e97606488b : q11EdgeS000G006082F03AtanShifted.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanShifted_exact : atanS q11EdgeS000G006082F03AtanReduced = q11EdgeS000G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082F03AtanReduced q11EdgeS000G006082F03AtanRatio q11EdgeS000G006082F03AtanIndex q11EdgeS000G006082F03AtanSeries q11EdgeS000G006082F03AtanShifted
    q11EdgeS000G006082F03AtanIndex_exact q11EdgeS000G006082F03AtanRatio_exact q11EdgeS000G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03AtanSeries.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f50d771eb8c23c1b
  have hBridge5 : q11EdgeS000G006082F03AtanSeries.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa57d7341f43f93
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082F03AtanSeries.lo) = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082F03AtanSeries.hi) = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082F03AtanShifted.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed52f53f4c0fc9d7
  have hBridge17 : q11EdgeS000G006082F03AtanShifted.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a8c74e97606488b
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082F03AtanSeries.lo) = q11EdgeS000G006082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082F03AtanSeries.hi) = q11EdgeS000G006082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79de1e74b908daca : q11EdgeS000G006082F03AtanPositive.lo = N3.frac (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee5ed3698349b02a : q11EdgeS000G006082F03AtanPositive.hi = N3.frac (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F03AtanPositive_exact : atanP q11EdgeS000G006082F03AtanMagnitude = q11EdgeS000G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082F03AtanMagnitude q11EdgeS000G006082F03AtanReduced q11EdgeS000G006082F03AtanShifted q11EdgeS000G006082F03AtanPositive
    q11EdgeS000G006082F03AtanReduced_exact q11EdgeS000G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03AtanMagnitude = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (29532416296409394777309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29475332561859394777308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082F03AtanShifted.lo = N3.frac (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed52f53f4c0fc9d7
  have hBridge24 : q11EdgeS000G006082F03AtanShifted.hi = N3.frac (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a8c74e97606488b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (2554296629247186776368893234401758836679468237752240848660050484768105067387634551721005871568128198071531169689008468025646336779869291824979303299181592373 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F03AtanShifted.hi) = N3.frac (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (2554296628045313584497236225319842834352930406925849953310629652938268735007267698376425384208366554792361005508799814251587719024113989903112199853493043403 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F03AtanShifted.lo) = N3.frac (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082F03AtanPositive.lo = N3.frac (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79de1e74b908daca
  have hBridge46 : q11EdgeS000G006082F03AtanPositive.hi = N3.frac (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5ed3698349b02a
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F03AtanShifted.hi) = q11EdgeS000G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F03AtanShifted.lo) = q11EdgeS000G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082F03AtanValue_exact : atanI q11EdgeS000G006082F03AtanArgument = q11EdgeS000G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082F03AtanArgument q11EdgeS000G006082F03AtanMagnitude q11EdgeS000G006082F03AtanPositive q11EdgeS000G006082F03AtanValue
    q11EdgeS000G006082F03AtanMagnitude_exact q11EdgeS000G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03AtanArgument = N3.frac (29532416296409394777309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (29532416296409394777309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532416296409394777309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F03AtanPositive.lo = N3.frac (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79de1e74b908daca
  have hBridge10 : q11EdgeS000G006082F03AtanPositive.hi = N3.frac (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee5ed3698349b02a
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1724983563175 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15074565525632326662326053834002861001412942839214036516698643051120265350873891625117122269666811165496882628377830839268288327977406863578542336526488339146262809826820096 rfl
  have hInt13 : (39543371219635012934040525226250815552905624200413015323923252220318915498811676801095597065848994425512879077898601641611605338870284204335085529682204611752884601027423071 : Int) * 1099511627776 < ((1724983563175 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10130542155167965736775506831569652470655200915317562362322700483219964881442102447484057441242650844564944839404381707502684547425910662932087325911706860853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G006082F03AtanPositive.lo) = N3.frac (1724983563175) 1099511627776 := root129_rdn_cert (1724983563175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1724983563177 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15074565664198871534256524840105968216005313527507394844512381057524817827255431619472757461845784968943422947608928123446936451729378328830463423005089806716909856564969471 rfl
  have hInt17 : (39543371219657936846059854769497230268729686878749010652196477094972116941318896839181737999865794458957229011872235573018383794937752001190680107793765735002693913890395297 : Int) * 1099511627776 ≤ (1724983563177 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10130542016601420864845035825466545256062830227024204034508962476815412405060562453128422249063677041118404520173284423324036423673939197680166239433105393283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G006082F03AtanPositive.hi) = N3.frac (1724983563177) 1099511627776 := root129_rup_cert (1724983563177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082F03AtanValue.lo = N3.frac (1724983563175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082F03AtanValue.hi = N3.frac (1724983563177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724983563175 : Int) * 1099511627776 = (1724983563175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082F03AtanPositive.lo) = q11EdgeS000G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724983563177 : Int) * 1099511627776 = (1724983563177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082F03AtanPositive.hi) = q11EdgeS000G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082F03 : EV := ⟨⟨((2529641501701 : Rat) / 549755813888), ((5059283003409 : Rat) / 1099511627776)⟩, ⟨((3905526035595 : Rat) / 2199023255552), ((3905526035597 : Rat) / 2199023255552)⟩, ⟨((1724983563175 : Rat) / 1099511627776), ((1724983563177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082F03AtU_exact : edge q11EdgeS000G006082F03U q11EdgeS000G006082Y = q11EdgeS000G006082F03 := by
  refine q11Edge082_exact q11EdgeS000G006082F03U q11EdgeS000G006082Y q11EdgeS000G006082F03LogArgument q11EdgeS000G006082F03AtanArgument q11EdgeS000G006082F03LogValue q11EdgeS000G006082F03AtanValue q11EdgeS000G006082F03
    q11EdgeS000G006082F03LogArgument_exact q11EdgeS000G006082F03AtanArgument_exact q11EdgeS000G006082F03LogValue_exact q11EdgeS000G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F03U = N3.frac (29532416296409394777309) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (29532416296409394777309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532416296409394777309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082F03LogValue.lo = N3.frac (3905526035595) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G006082F03LogValue.hi = N3.frac (3905526035597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905526035595 : Int) * (2199023255552 : Int) = (3905526035595 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) = N3.frac (3905526035595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905526035597 : Int) * (2199023255552 : Int) = (3905526035597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) = N3.frac (3905526035597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082F03AtanValue.lo = N3.frac (1724983563175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082F03AtanValue.hi = N3.frac (1724983563177) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905526035595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706502780043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706502780043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29532416296409394777309 : Int) * (1706502780043 : Int) * (10995389561384533378528874332160000 : Int) = (50397150511209830106340893394444287 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (50397150511209830106340893394444287) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1724983563175 : Int) * (8590148094831666701975683072 : Int) = (153857037224054461244140625 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.lo) = N3.frac (153857037224054461244140625) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50397150511209830106340893394444287 : Int) * 8590148094831666701975683072 + (153857037224054461244140625 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (50594087518856619816733393394444287 : Int) * 10995389561384533378528874332160000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.lo)) = N3.frac (50594087518856619816733393394444287) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905526035597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706502780045 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706502780045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29532416296409394777309 : Int) * (1706502780045 : Int) * (2199077912276906675705774866432000 : Int) = (10079430102253778987786742436799781 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (10079430102253778987786742436799781) (2199077912276906675705774866432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1724983563177 : Int) * (8590148094831666701975683072 : Int) = (153857037224232847914609375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.hi) = N3.frac (153857037224232847914609375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199077912276906675705774866432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10079430102253778987786742436799781 : Int) * 8590148094831666701975683072 + (153857037224232847914609375 : Int) * 2199077912276906675705774866432000) * (2199077912276906675705774866432000 : Int) = (10118817503783182596852882436799781 : Int) * 2199077912276906675705774866432000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.hi)) = N3.frac (10118817503783182596852882436799781) (2199077912276906675705774866432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5059283003402 : Int) * 10995389561384533378528874332160000 ≤ (50594087518856619816733393394444287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2905676295830702552932276305395712 rfl
  have hInt80 : (50594087518856619816733393394444287 : Int) * 1099511627776 < ((5059283003402 : Int)+1) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8089713265553830825596598026764287 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.lo))) = N3.frac (5059283003402) 1099511627776 := root129_rdn_cert (5059283003402 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199077912276906675705774866432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5059283003409 : Int)-1) * 2199077912276906675705774866432000 < (10118817503783182596852882436799781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425373215109808511319650710061055 rfl
  have hInt84 : (10118817503783182596852882436799781 : Int) * 1099511627776 ≤ (5059283003409 : Int) * 2199077912276906675705774866432000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1773704697167098164386124156370944 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.hi))) = N3.frac (5059283003409) 1099511627776 := root129_rup_cert (5059283003409 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082F03.g.lo = N3.frac (2529641501701) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5059283003402 : Int) * 549755813888 = (2529641501701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.lo))) = q11EdgeS000G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082F03.g.hi = N3.frac (5059283003409) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5059283003409 : Int) * 1099511627776 = (5059283003409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F03AtanValue.hi))) = q11EdgeS000G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082F03.l.lo = N3.frac (3905526035595) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905526035595 : Int) * 2199023255552 = (3905526035595 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.lo) = q11EdgeS000G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082F03.l.hi = N3.frac (3905526035597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905526035597 : Int) * 2199023255552 = (3905526035597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F03LogValue.hi) = q11EdgeS000G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082F03.a.lo = N3.frac (1724983563175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724983563175 : Int) * 1099511627776 = (1724983563175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082F03AtanValue.lo = q11EdgeS000G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082F03.a.hi = N3.frac (1724983563177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724983563177 : Int) * 1099511627776 = (1724983563177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082F03AtanValue.hi = q11EdgeS000G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082F03_exact : edge (q11EdgeS000G006082X + frequencyEdge 3) q11EdgeS000G006082Y = q11EdgeS000G006082F03 := by
  rw [q11EdgeS000G006082F03U_exact]
  exact q11EdgeS000G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
