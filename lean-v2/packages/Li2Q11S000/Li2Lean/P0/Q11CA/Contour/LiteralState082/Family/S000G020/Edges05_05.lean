/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P05U : Rat := ((3827866264895859217037 : Rat) / 2500618157534277002500)
def q11EdgeS000G020082P05LogArgument : Rat := ((14660664341741531317206961416286146671059369 : Rat) / 6253091169790122195923520700400385006250000)
def q11EdgeS000G020082P05AtanArgument : Rat := ((3827866264895859217037 : Rat) / 90023329275000000000)
theorem q11EdgeS000G020082P05U_exact : q11EdgeS000G020082X - pinnedEdge 5 = q11EdgeS000G020082P05U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (28 : Int) * 5001236315068554005000) * (2500618157534277002500 : Int) = (3827866264895859217037 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 5) = N3.frac (3827866264895859217037) (2500618157534277002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P05U = N3.frac (3827866264895859217037) (2500618157534277002500) := rfl
  have hInt9 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827866264895859217037 : Int) * 2500618157534277002500 = (3827866264895859217037 : Int) * 2500618157534277002500 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 5) = q11EdgeS000G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P05LogArgument_exact : q11EdgeS000G020082P05U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P05LogArgument := by
  have hBridge1 : q11EdgeS000G020082P05U = N3.frac (3827866264895859217037) (2500618157534277002500) := rfl
  have hInt2 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827866264895859217037 : Int) * (3827866264895859217037 : Int) * (6253091169790122195923520700400385006250000 : Int) = (14652560141927776245181336416286146671059369 : Int) * 2500618157534277002500 * 2500618157534277002500 := rfl
  have hBridge6 : (q11EdgeS000G020082P05U * q11EdgeS000G020082P05U) = N3.frac (14652560141927776245181336416286146671059369) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05U ^ 2) = (q11EdgeS000G020082P05U * q11EdgeS000G020082P05U) := pow_two q11EdgeS000G020082P05U
  have hBridge8 : (q11EdgeS000G020082P05U ^ 2) = N3.frac (14652560141927776245181336416286146671059369) (6253091169790122195923520700400385006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14652560141927776245181336416286146671059369 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 6253091169790122195923520700400385006250000) * (6253091169790122195923520700400385006250000 : Int) = (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P05U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P05LogArgument = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := rfl
  have hInt23 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 = (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P05U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P05AtanArgument_exact : q11EdgeS000G020082P05U / q11EdgeS000G020082Y = q11EdgeS000G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P05U = N3.frac (3827866264895859217037) (2500618157534277002500) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827866264895859217037 : Int) * 1000247263013710801 * (90023329275000000000 : Int) = (3827866264895859217037 : Int) * 2500618157534277002500 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P05U / q11EdgeS000G020082Y) = N3.frac (3827866264895859217037) (90023329275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P05AtanArgument = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hInt10 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827866264895859217037 : Int) * 90023329275000000000 = (3827866264895859217037 : Int) * 90023329275000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P05U / q11EdgeS000G020082Y) = q11EdgeS000G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P05LogK : Int := 1
def q11EdgeS000G020082P05LogDown : Rat := ((644464092917 : Rat) / 549755813888)
def q11EdgeS000G020082P05LogUp : Rat := ((1288928185835 : Rat) / 1099511627776)
def q11EdgeS000G020082P05LogY : Rat := ((94708279029 : Rat) / 1194219906805)
theorem q11EdgeS000G020082P05LogK_exact : logRed q11EdgeS000G020082P05LogArgument = q11EdgeS000G020082P05LogK := by
  have hBridge1 : q11EdgeS000G020082P05LogArgument = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := rfl
  have hInt2 : (6253091169790122195923520700400385006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (563934913254021468781834497909235019130729 : Int) * 14660664341741531317206961416286146671059369 + (-1322171746631327418189151392296296690054229 : Int) * 6253091169790122195923520700400385006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P05LogArgument.num = (14660664341741531317206961416286146671059369 : Int) ∧ q11EdgeS000G020082P05LogArgument.den = (6253091169790122195923520700400385006250000 : Nat) := N3.canonical hInt2 (563934913254021468781834497909235019130729) (-1322171746631327418189151392296296690054229) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14660664341741531317206961416286146671059369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14660664341741531317206961416286146671059369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14660664341741531317206961416286146671059369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6253091169790122195923520700400385006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6253091169790122195923520700400385006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6253091169790122195923520700400385006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12506182339580244391847041400800770012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14660664341741531317206961416286146671059369 : Int) * 1 * (12506182339580244391847041400800770012500000 : Int) = (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P05LogArgument / pow2z (1 : Int)) = N3.frac (14660664341741531317206961416286146671059369) (12506182339580244391847041400800770012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12506182339580244391847041400800770012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12506182339580244391847041400800770012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14660664341741531317206961416286146671059369 : Int) * 3 ≤ (4 : Int) * 12506182339580244391847041400800770012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6042736333096383615767281354344640036821893 rfl
  have hBridge42 : (q11EdgeS000G020082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12506182339580244391847041400800770012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12506182339580244391847041400800770012499999 rfl
  have hInt45 : (2 : Int) * 12506182339580244391847041400800770012500000 ≤ (14660664341741531317206961416286146671059369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18969628346064105167926801447256899988178107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14660664341741531317206961416286146671059369 : Int) - (Nat.log2 6253091169790122195923520700400385006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G020082P05LogDown_exact : rdn (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK) = q11EdgeS000G020082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogArgument = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := rfl
  have hInt10 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12506182339580244391847041400800770012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14660664341741531317206961416286146671059369 : Int) * 1 * (12506182339580244391847041400800770012500000 : Int) = (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK) = N3.frac (14660664341741531317206961416286146671059369) (12506182339580244391847041400800770012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12506182339580244391847041400800770012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288928185834 : Int) * 12506182339580244391847041400800770012500000 ≤ (14660664341741531317206961416286146671059369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1416504195347851545180915813275936600433344 rfl
  have hInt18 : (14660664341741531317206961416286146671059369 : Int) * 1099511627776 < ((1288928185834 : Int)+1) * 12506182339580244391847041400800770012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11089678144232392846666125587524833412066655 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK)) = N3.frac (1288928185834) 1099511627776 := root129_rdn_cert (1288928185834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P05LogDown = N3.frac (644464092917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288928185834 : Int) * 549755813888 = (644464092917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK)) = q11EdgeS000G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P05LogUp_exact : rup (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK) = q11EdgeS000G020082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogArgument = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := rfl
  have hInt10 : (6253091169790122195923520700400385006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12506182339580244391847041400800770012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14660664341741531317206961416286146671059369 : Int) * 1 * (12506182339580244391847041400800770012500000 : Int) = (14660664341741531317206961416286146671059369 : Int) * 6253091169790122195923520700400385006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK) = N3.frac (14660664341741531317206961416286146671059369) (12506182339580244391847041400800770012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12506182339580244391847041400800770012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288928185835 : Int)-1) * 12506182339580244391847041400800770012500000 < (14660664341741531317206961416286146671059369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1416504195347851545180915813275936600433343 rfl
  have hInt18 : (14660664341741531317206961416286146671059369 : Int) * 1099511627776 ≤ (1288928185835 : Int) * 12506182339580244391847041400800770012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11089678144232392846666125587524833412066656 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK)) = N3.frac (1288928185835) 1099511627776 := root129_rup_cert (1288928185835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P05LogUp = N3.frac (1288928185835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288928185835 : Int) * 1099511627776 = (1288928185835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P05LogArgument / pow2z q11EdgeS000G020082P05LogK)) = q11EdgeS000G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P05LogY_exact : logCoordinate q11EdgeS000G020082P05LogDown = q11EdgeS000G020082P05LogY := by
  have hBridge1 : q11EdgeS000G020082P05LogDown = N3.frac (644464092917) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((644464092917 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (94708279029 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P05LogDown - (1 : Rat)) = N3.frac (94708279029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((644464092917 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1194219906805 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P05LogDown + (1 : Rat)) = N3.frac (1194219906805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94708279029 : Int) * 549755813888 * (1194219906805 : Int) = (94708279029 : Int) * 549755813888 * (1194219906805 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P05LogDown - (1 : Rat)) / (q11EdgeS000G020082P05LogDown + (1 : Rat))) = N3.frac (94708279029) (1194219906805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P05LogDown = ((q11EdgeS000G020082P05LogDown - (1 : Rat)) / (q11EdgeS000G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P05LogDown = N3.frac (94708279029) (1194219906805) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt23 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94708279029 : Int) * 1194219906805 = (94708279029 : Int) * 1194219906805 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P05LogDown = q11EdgeS000G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P05LogH0 : Rat := ((65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676 : Rat) / 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875)
def q11EdgeS000G020082P05LogH1 : Rat := ((45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683 : Rat) / 136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625)
def q11EdgeS000G020082P05LogH2 : Rat := ((6410394062459113793780662204856846766804569086286109346404003173653931296 : Rat) / 31907922085323314658216163041815029872189389228008165814861076504277671875)
def q11EdgeS000G020082P05LogH3 : Rat := ((22483300382112458129861995094885451691735568684167 : Rat) / 156613051049001550266298416459383606023732963848125)
def q11EdgeS000G020082P05LogH4 : Rat := ((15768499966952486029033844 : Rat) / 141189957395124945645494475)
def q11EdgeS000G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P05LogP1 : Rat := ((8969658116634921182841 : Rat) / 1426161185809342885308025)
def q11EdgeS000G020082P05LogP2 : Rat := ((80454766729314721337783316083532214552831281 : Rat) / 2033935727909111042419459954017968909399129400625)
def q11EdgeS000G020082P05LogP3 : Rat := ((721651751415567001022699734299187747163968063625538426818025249321 : Rat) / 2900720189574846787110560276528639079289944475273469619532825136752515625)
def q11EdgeS000G020082P05LogP4 : Rat := ((6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961 : Rat) / 4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625)
def q11EdgeS000G020082P05LogP5 : Rat := ((58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201 : Rat) / 5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625)
def q11EdgeS000G020082P05LogP6 : Rat := ((520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041 : Rat) / 8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625)
theorem q11EdgeS000G020082P05LogH6_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 6 0 = q11EdgeS000G020082P05LogH6 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P05LogH5_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 5 1 = q11EdgeS000G020082P05LogH5 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1426161185809342885308025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH6)) = q11EdgeS000G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 5 0 q11EdgeS000G020082P05LogH6 q11EdgeS000G020082P05LogH5 q11EdgeS000G020082P05LogH6_exact hBridge32
theorem q11EdgeS000G020082P05LogH4_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 4 2 = q11EdgeS000G020082P05LogH4 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH4 = N3.frac (15768499966952486029033844) (141189957395124945645494475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15687773043902771738388275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (1 : Int) * (15687773043902771738388275 : Int) = (8969658116634921182841 : Int) * 1426161185809342885308025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH5) = N3.frac (8969658116634921182841) (15687773043902771738388275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15687773043902771738388275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (141189957395124945645494475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15687773043902771738388275 + (8969658116634921182841 : Int) * 9) * (141189957395124945645494475 : Int) = (15768499966952486029033844 : Int) * 9 * 15687773043902771738388275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH5)) = N3.frac (15768499966952486029033844) (141189957395124945645494475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141189957395124945645494475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141189957395124945645494475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15768499966952486029033844 : Int) * 141189957395124945645494475 = (15768499966952486029033844 : Int) * 141189957395124945645494475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH5)) = q11EdgeS000G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 4 1 q11EdgeS000G020082P05LogH5 q11EdgeS000G020082P05LogH4 q11EdgeS000G020082P05LogH5_exact hBridge32
theorem q11EdgeS000G020082P05LogH3_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 3 3 = q11EdgeS000G020082P05LogH3 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH3 = N3.frac (22483300382112458129861995094885451691735568684167) (156613051049001550266298416459383606023732963848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH4 = N3.frac (15768499966952486029033844) (141189957395124945645494475) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (141189957395124945645494475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22373293007000221466614059494197658003390423406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (15768499966952486029033844 : Int) * (22373293007000221466614059494197658003390423406875 : Int) = (15715339301748094749705085812541955477877896756 : Int) * 1426161185809342885308025 * 141189957395124945645494475 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH4) = N3.frac (15715339301748094749705085812541955477877896756) (22373293007000221466614059494197658003390423406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22373293007000221466614059494197658003390423406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156613051049001550266298416459383606023732963848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22373293007000221466614059494197658003390423406875 + (15715339301748094749705085812541955477877896756 : Int) * 7) * (156613051049001550266298416459383606023732963848125 : Int) = (22483300382112458129861995094885451691735568684167 : Int) * 7 * 22373293007000221466614059494197658003390423406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH4)) = N3.frac (22483300382112458129861995094885451691735568684167) (156613051049001550266298416459383606023732963848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156613051049001550266298416459383606023732963848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156613051049001550266298416459383606023732963848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22483300382112458129861995094885451691735568684167 : Int) * 156613051049001550266298416459383606023732963848125 = (22483300382112458129861995094885451691735568684167 : Int) * 156613051049001550266298416459383606023732963848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH4)) = q11EdgeS000G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 3 2 q11EdgeS000G020082P05LogH4 q11EdgeS000G020082P05LogH3 q11EdgeS000G020082P05LogH4_exact hBridge32
theorem q11EdgeS000G020082P05LogH2_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 2 4 = q11EdgeS000G020082P05LogH2 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH2 = N3.frac (6410394062459113793780662204856846766804569086286109346404003173653931296) (31907922085323314658216163041815029872189389228008165814861076504277671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH3 = N3.frac (22483300382112458129861995094885451691735568684167) (156613051049001550266298416459383606023732963848125) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156613051049001550266298416459383606023732963848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (22483300382112458129861995094885451691735568684167 : Int) * (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) = (28809645394450862137429596493840792366691240684476183431787872798396921 : Int) * 1426161185809342885308025 * 156613051049001550266298416459383606023732963848125 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH3) = N3.frac (28809645394450862137429596493840792366691240684476183431787872798396921) (31907922085323314658216163041815029872189389228008165814861076504277671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31907922085323314658216163041815029872189389228008165814861076504277671875 + (28809645394450862137429596493840792366691240684476183431787872798396921 : Int) * 5) * (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) = (6410394062459113793780662204856846766804569086286109346404003173653931296 : Int) * 5 * 31907922085323314658216163041815029872189389228008165814861076504277671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH3)) = N3.frac (6410394062459113793780662204856846766804569086286109346404003173653931296) (31907922085323314658216163041815029872189389228008165814861076504277671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6410394062459113793780662204856846766804569086286109346404003173653931296 : Int) * 31907922085323314658216163041815029872189389228008165814861076504277671875 = (6410394062459113793780662204856846766804569086286109346404003173653931296 : Int) * 31907922085323314658216163041815029872189389228008165814861076504277671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH3)) = q11EdgeS000G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 2 3 q11EdgeS000G020082P05LogH3 q11EdgeS000G020082P05LogH2 q11EdgeS000G020082P05LogH3_exact hBridge32
theorem q11EdgeS000G020082P05LogH1_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 1 5 = q11EdgeS000G020082P05LogH1 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH1 = N3.frac (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683) (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH2 = N3.frac (6410394062459113793780662204856846766804569086286109346404003173653931296) (31907922085323314658216163041815029872189389228008165814861076504277671875) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31907922085323314658216163041815029872189389228008165814861076504277671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (6410394062459113793780662204856846766804569086286109346404003173653931296 : Int) * (45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875 : Int) = (57499043133164695939165730832796507216456934694945948495184201619421437329346670322446068091936 : Int) * 1426161185809342885308025 * 31907922085323314658216163041815029872189389228008165814861076504277671875 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH2) = N3.frac (57499043133164695939165730832796507216456934694945948495184201619421437329346670322446068091936) (45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875 + (57499043133164695939165730832796507216456934694945948495184201619421437329346670322446068091936 : Int) * 3) * (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 : Int) = (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683 : Int) * 3 * 45505839997916819265808658413443299900822003419916377068763951818831556897591560761625989254296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH2)) = N3.frac (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683) (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683 : Int) * 136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 = (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683 : Int) * 136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH2)) = q11EdgeS000G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 1 4 q11EdgeS000G020082P05LogH2 q11EdgeS000G020082P05LogH1 q11EdgeS000G020082P05LogH2_exact hBridge32
theorem q11EdgeS000G020082P05LogH0_exact : hsum (q11EdgeS000G020082P05LogY ^ 2) 0 6 = q11EdgeS000G020082P05LogH0 := by
  have hBridge1 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt2 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge6 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge8 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P05LogH0 = N3.frac (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676) (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P05LogH1 = N3.frac (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683) (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625) := rfl
  have hInt19 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8969658116634921182841 : Int) * (45678337127316313353626155605941689422471374224001214914249504423689821209579600772593327458572683 : Int) * (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) = (136573022456139679736879221449051164861620578373925027479074640422701217737860602107336566496370544257302080105310310801 : Int) * 1426161185809342885308025 * 136517519993750457797425975240329899702466010259749131206291855456494670692774682284877967762890625 := rfl
  have hBridge23 : ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH1) = N3.frac (136573022456139679736879221449051164861620578373925027479074640422701217737860602107336566496370544257302080105310310801) (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 + (136573022456139679736879221449051164861620578373925027479074640422701217737860602107336566496370544257302080105310310801 : Int) * 1) * (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) = (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676 : Int) * 1 * 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH1)) = N3.frac (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676) (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676 : Int) * 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 = (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676 : Int) * 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P05LogY ^ 2) * q11EdgeS000G020082P05LogH1)) = q11EdgeS000G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 0 5 q11EdgeS000G020082P05LogH1 q11EdgeS000G020082P05LogH0 q11EdgeS000G020082P05LogH1_exact hBridge32
theorem q11EdgeS000G020082P05LogP0_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P05LogP0 := by
  have hBridge1 : q11EdgeS000G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P05LogP1_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P05LogP1 := by
  have hBridge1 : q11EdgeS000G020082P05LogP1 = N3.frac (8969658116634921182841) (1426161185809342885308025) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8969658116634921182841 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP0 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8969658116634921182841 : Int) * 1426161185809342885308025 = (8969658116634921182841 : Int) * 1426161185809342885308025 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP0 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 0 q11EdgeS000G020082P05LogP0 q11EdgeS000G020082P05LogP1 q11EdgeS000G020082P05LogP0_exact hBridge19
theorem q11EdgeS000G020082P05LogP2_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P05LogP2 := by
  have hBridge1 : q11EdgeS000G020082P05LogP2 = N3.frac (80454766729314721337783316083532214552831281) (2033935727909111042419459954017968909399129400625) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP1 = N3.frac (8969658116634921182841) (1426161185809342885308025) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2033935727909111042419459954017968909399129400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8969658116634921182841 : Int) * (8969658116634921182841 : Int) * (2033935727909111042419459954017968909399129400625 : Int) = (80454766729314721337783316083532214552831281 : Int) * 1426161185809342885308025 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP1 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (80454766729314721337783316083532214552831281) (2033935727909111042419459954017968909399129400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2033935727909111042419459954017968909399129400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2033935727909111042419459954017968909399129400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80454766729314721337783316083532214552831281 : Int) * 2033935727909111042419459954017968909399129400625 = (80454766729314721337783316083532214552831281 : Int) * 2033935727909111042419459954017968909399129400625 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP1 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 1 q11EdgeS000G020082P05LogP1 q11EdgeS000G020082P05LogP2 q11EdgeS000G020082P05LogP1_exact hBridge19
theorem q11EdgeS000G020082P05LogP3_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P05LogP3 := by
  have hBridge1 : q11EdgeS000G020082P05LogP3 = N3.frac (721651751415567001022699734299187747163968063625538426818025249321) (2900720189574846787110560276528639079289944475273469619532825136752515625) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP2 = N3.frac (80454766729314721337783316083532214552831281) (2033935727909111042419459954017968909399129400625) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (2033935727909111042419459954017968909399129400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2900720189574846787110560276528639079289944475273469619532825136752515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80454766729314721337783316083532214552831281 : Int) * (8969658116634921182841 : Int) * (2900720189574846787110560276528639079289944475273469619532825136752515625 : Int) = (721651751415567001022699734299187747163968063625538426818025249321 : Int) * 2033935727909111042419459954017968909399129400625 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP2 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (721651751415567001022699734299187747163968063625538426818025249321) (2900720189574846787110560276528639079289944475273469619532825136752515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2900720189574846787110560276528639079289944475273469619532825136752515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2900720189574846787110560276528639079289944475273469619532825136752515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (721651751415567001022699734299187747163968063625538426818025249321 : Int) * 2900720189574846787110560276528639079289944475273469619532825136752515625 = (721651751415567001022699734299187747163968063625538426818025249321 : Int) * 2900720189574846787110560276528639079289944475273469619532825136752515625 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP2 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 2 q11EdgeS000G020082P05LogP2 q11EdgeS000G020082P05LogP3 q11EdgeS000G020082P05LogP2_exact hBridge19
theorem q11EdgeS000G020082P05LogP4_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P05LogP4 := by
  have hBridge1 : q11EdgeS000G020082P05LogP4 = N3.frac (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961) (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP3 = N3.frac (721651751415567001022699734299187747163968063625538426818025249321) (2900720189574846787110560276528639079289944475273469619532825136752515625) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (2900720189574846787110560276528639079289944475273469619532825136752515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (721651751415567001022699734299187747163968063625538426818025249321 : Int) * (8969658116634921182841 : Int) * (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 : Int) = (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961 : Int) * 2900720189574846787110560276528639079289944475273469619532825136752515625 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP3 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961) (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961 : Int) * 4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 = (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961 : Int) * 4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP3 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 3 q11EdgeS000G020082P05LogP3 q11EdgeS000G020082P05LogP4 q11EdgeS000G020082P05LogP3_exact hBridge19
theorem q11EdgeS000G020082P05LogP5_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P05LogP5 := by
  have hBridge1 : q11EdgeS000G020082P05LogP5 = N3.frac (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201) (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP4 = N3.frac (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961) (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6472969489468447023073090068417772520549458827278495781110447437515830046394693252100961 : Int) * (8969658116634921182841 : Int) * (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 : Int) = (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201 : Int) * 4136894545265165387800787128494845445529273038174216097160359256257414263417414614693271750390625 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP4 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201) (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201 : Int) * 5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 = (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201 : Int) * 5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP4 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 4 q11EdgeS000G020082P05LogP4 q11EdgeS000G020082P05LogP5 q11EdgeS000G020082P05LogP4_exact hBridge19
theorem q11EdgeS000G020082P05LogP6_exact : (q11EdgeS000G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P05LogP6 := by
  have hBridge1 : q11EdgeS000G020082P05LogP6 = N3.frac (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041) (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625) := rfl
  have hBridge2 : q11EdgeS000G020082P05LogP5 = N3.frac (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201) (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625) := rfl
  have hBridge3 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hInt4 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge8 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge10 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge9.trans hBridge8
  have hInt11 : (5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58060323319940857811170591869619380132624971895600130253167175608571141365611125119756665432218779166472810201 : Int) * (8969658116634921182841 : Int) * (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 : Int) = (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041 : Int) * 5899878430243570576166894102377091475412102364079487226600082608202610972374931799030365183050283048131668345367197265625 * 1426161185809342885308025 := rfl
  have hBridge15 : (q11EdgeS000G020082P05LogP5 * (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041) (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041 : Int) * 8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 = (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041 : Int) * 8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 := rfl
  have hBridge19 : (q11EdgeS000G020082P05LogP5 * (q11EdgeS000G020082P05LogY ^ 2)) = q11EdgeS000G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05LogY ^ 2) 5 q11EdgeS000G020082P05LogP5 q11EdgeS000G020082P05LogP6 q11EdgeS000G020082P05LogP5_exact hBridge19
def q11EdgeS000G020082P05LogPositive : QI := ⟨((468442576823 : Rat) / 549755813888), ((58555322103 : Rat) / 68719476736)⟩
theorem q11EdgeS000G020082P05LogPositive_exact : logPos q11EdgeS000G020082P05LogArgument q11EdgeS000G020082P05LogK = q11EdgeS000G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P05LogArgument q11EdgeS000G020082P05LogK q11EdgeS000G020082P05LogDown q11EdgeS000G020082P05LogUp q11EdgeS000G020082P05LogY q11EdgeS000G020082P05LogH0 q11EdgeS000G020082P05LogP6 q11EdgeS000G020082P05LogPositive
    q11EdgeS000G020082P05LogDown_exact q11EdgeS000G020082P05LogUp_exact q11EdgeS000G020082P05LogY_exact q11EdgeS000G020082P05LogH0_exact q11EdgeS000G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05LogDown = N3.frac (644464092917) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082P05LogUp = N3.frac (1288928185835) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P05LogY = N3.frac (94708279029) (1194219906805) := rfl
  have hBridge7 : q11EdgeS000G020082P05LogH0 = N3.frac (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676) (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875) := rfl
  have hBridge8 : q11EdgeS000G020082P05LogP6 = N3.frac (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041) (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (644464092917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644464092916 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1194219906805 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194219906804 rfl
  have hInt15 : (0 : Int) * 1194219906805 ≤ (94708279029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94708279029 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94708279029 : Int) * (65035235755135416017572714347597057394394746583248284520079983330651421913862110391441353580049484073705653879144480232676 : Int) * (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) = (6159375254614162499872272597729133807367665359978022907513316414677003634953657953983428128348774625280006669600911677681453451351604 : Int) * 1194219906805 * 64898662732679276337835835126148006229533126004874359492600908690228720696124249789334017013553113529448351799039169921875 := rfl
  have hBridge21 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0) = N3.frac (6159375254614162499872272597729133807367665359978022907513316414677003634953657953983428128348774625280006669600911677681453451351604) (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6159375254614162499872272597729133807367665359978022907513316414677003634953657953983428128348774625280006669600911677681453451351604 : Int) * (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) = (12318750509228324999744545195458267614735330719956045815026632829354007269907315907966856256697549250560013339201823355362906902703208 : Int) * 1 * 77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) = N3.frac (12318750509228324999744545195458267614735330719956045815026632829354007269907315907966856256697549250560013339201823355362906902703208) (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10048378411056041730289602568330017501526631454041743919675708778691069682590387906654008372260052355783037814529110992192908225333527926269529837012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94708279029 : Int) * (520781250321155309064396040347487713250181530033905075626186908066111949237346304824068085641062570232482800892197126018684210961041 : Int) * (10048378411056041730289602568330017501526631454041743919675708778691069682590387906654008372260052355783037814529110992192908225333527926269529837012939453125 : Int) = (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 1194219906805 * 8414177618207135083237223167107426236458290399400544030253562725604870036790751273105519309112997913758669581206413066875930727031779765869140625 := rfl
  have hBridge31 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) = N3.frac (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189) (10048378411056041730289602568330017501526631454041743919675708778691069682590387906654008372260052355783037814529110992192908225333527926269529837012939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1194219906805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94708279029 : Int) * (94708279029 : Int) * (1426161185809342885308025 : Int) = (8969658116634921182841 : Int) * 1194219906805 * 1194219906805 := rfl
  have hBridge36 : (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) = N3.frac (8969658116634921182841) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082P05LogY ^ 2) = (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogY) := pow_two q11EdgeS000G020082P05LogY
  have hBridge38 : (q11EdgeS000G020082P05LogY ^ 2) = N3.frac (8969658116634921182841) (1426161185809342885308025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1426161185809342885308025 - (8969658116634921182841 : Int) * 1) * (1426161185809342885308025 : Int) = (1417191527692707964125184 : Int) * 1 * 1426161185809342885308025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2)) = N3.frac (1417191527692707964125184) (1426161185809342885308025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (10048378411056041730289602568330017501526631454041743919675708778691069682590387906654008372260052355783037814529110992192908225333527926269529837012939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1426161185809342885308025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9985180422027474041177195119560313942046047641477858171751490825575097384762048815980967331199469616346089421229076528331993097285969313339854028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1417191527692707964125184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 1426161185809342885308025 * (9985180422027474041177195119560313942046047641477858171751490825575097384762048815980967331199469616346089421229076528331993097285969313339854028800000000000 : Int) = (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 10048378411056041730289602568330017501526631454041743919675708778691069682590387906654008372260052355783037814529110992192908225333527926269529837012939453125 * (1417191527692707964125184 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))) = N3.frac (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189) (9985180422027474041177195119560313942046047641477858171751490825575097384762048815980967331199469616346089421229076528331993097285969313339854028800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9985180422027474041177195119560313942046047641477858171751490825575097384762048815980967331199469616346089421229076528331993097285969313339854028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * (4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 : Int) = (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 1 * 9985180422027474041177195119560313942046047641477858171751490825575097384762048815980967331199469616346089421229076528331993097285969313339854028800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2)))) = N3.frac (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189) (4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G020082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G020082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G020082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288928185835 : Int) * 549755813888 - (644464092917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288928185834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (644464092917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1288928185834 : Int) = (1 : Int) * 1099511627776 * (644464092917 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) / q11EdgeS000G020082P05LogDown) = N3.frac (1) (1288928185834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12318750509228324999744545195458267614735330719956045815026632829354007269907315907966856256697549250560013339201823355362906902703208 : Int) * 4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 - (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375) * (54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000 : Int) = (8729014426718764496671283288259701731376350879298484407563848930499604582534886244571801162150224226400589610209031968986661653807105931343415239144215794057 : Int) * 77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 * 4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) = N3.frac (8729014426718764496671283288259701731376350879298484407563848930499604582534886244571801162150224226400589610209031968986661653807105931343415239144215794057) (54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8729014426718764496671283288259701731376350879298484407563848930499604582534886244571801162150224226400589610209031968986661653807105931343415239144215794057 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000) * (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Int) = (456988403708277939453729006676578327742411239901329326955927152350923345463913008681855641277052755706508319936922413598509122922090480645686287439969461427189112897 : Int) * 54918492321151107226474573157581726681253262028128219944633199540663035616191268487895320321597082889903491816759920905825962035072831223369197158400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogK : Rat) * L2.lo)) = N3.frac (456988403708277939453729006676578327742411239901329326955927152350923345463913008681855641277052755706508319936922413598509122922090480645686287439969461427189112897) (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12318750509228324999744545195458267614735330719956045815026632829354007269907315907966856256697549250560013339201823355362906902703208 : Int) * 4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 + (49322295968487472872515553118592608465647332831353225732904256588432101267521677584779929009787622241625890506341655559849420119134971276309189 : Int) * 77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375) * (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) = (1745802885343969917436518002532579414708991983336945729777227740293145695235966350159937327811417876967760987579669547715560234045884523717207241702458919243 : Int) * 77503274960389372016125152719737817418069609176201379568987924263103257443859876308119010680941683661055395308509411592646121630859375 * 4992590211013737020588597559780156971023023820738929085875745412787548692381024407990483665599734808173044710614538264165996548642984656669927014400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) = N3.frac (1745802885343969917436518002532579414708991983336945729777227740293145695235966350159937327811417876967760987579669547715560234045884523717207241702458919243) (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288928185834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1745802885343969917436518002532579414708991983336945729777227740293145695235966350159937327811417876967760987579669547715560234045884523717207241702458919243 : Int) * 1288928185834 + (1 : Int) * 10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000) * (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) = (1745802885352491492637484864567401433667693535452274449927327872818173169425507556948863963965017272043614279657939255790936867730329153899755189222458919243 : Int) * 10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 * 1288928185834 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) / q11EdgeS000G020082P05LogDown)) = N3.frac (1745802885352491492637484864567401433667693535452274449927327872818173169425507556948863963965017272043614279657939255790936867730329153899755189222458919243) (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1745802885352491492637484864567401433667693535452274449927327872818173169425507556948863963965017272043614279657939255790936867730329153899755189222458919243 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000) * (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Int) = (456988403708704628580399509868946067431752952509927662588290860315956445898847429968117181250598199088396768261163247513137308241048486105268188504453364096929046463 : Int) * 10983698464230221445294914631516345336250652405625643988926639908132607123238253697579064064319416577980698363351984181165192407014566244673839431680000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) / q11EdgeS000G020082P05LogDown)) + ((q11EdgeS000G020082P05LogK : Rat) * L2.hi)) = N3.frac (456988403708704628580399509868946067431752952509927662588290860315956445898847429968117181250598199088396768261163247513137308241048486105268188504453364096929046463) (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936885153646 : Int) * 536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 ≤ (456988403708277939453729006676578327742411239901329326955927152350923345463913008681855641277052755706508319936922413598509122922090480645686287439969461427189112897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221013129418609867538699622054436936773064393728322386715612318055026649617414785453763797175464747138199434461148141117720176281069572684427281538745625565905027072 rfl
  have hInt114 : (456988403708277939453729006676578327742411239901329326955927152350923345463913008681855641277052755706508319936922413598509122922090480645686287439969461427189112897 : Int) * 1099511627776 < ((936885153646 : Int)+1) * 536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315300272155131413969841131437572112848549493265117261181196271209260807571953070873338940340131765458514352811897961478236484217688544731287534461254374434094972927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogK : Rat) * L2.lo))) = N3.frac (936885153646) 1099511627776 := root129_rdn_cert (936885153646 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936885153648 : Int)-1) * 536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 < (456988403708704628580399509868946067431752952509927662588290860315956445898847429968117181250598199088396768261163247513137308241048486105268188504453364096929046463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153849384064673406275416793980374875326989691639485589919444477725578316698016411104103490387682448378384384108604296378265850833502471067995431293652119308665356287 rfl
  have hInt118 : (456988403708704628580399509868946067431752952509927662588290860315956445898847429968117181250598199088396768261163247513137308241048486105268188504453364096929046463 : Int) * 1099511627776 ≤ (936885153648 : Int) * 536313401573741281508540753492009049621613886993439647896808589264287457189367856327102737515596512596713787273046102595956660498758117415714816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382464017509067875233123959511634174294624195353954057977364111538709140491351445222999247127914064218329403164441806217690809665255646347719384706347880691334643712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) / q11EdgeS000G020082P05LogDown)) + ((q11EdgeS000G020082P05LogK : Rat) * L2.hi))) = N3.frac (936885153648) 1099511627776 := root129_rup_cert (936885153648 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082P05LogPositive.lo = N3.frac (468442576823) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G020082P05LogPositive.hi = N3.frac (58555322103) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936885153646 : Int) * 549755813888 = (468442576823 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogK : Rat) * L2.lo))) = q11EdgeS000G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936885153648 : Int) * 68719476736 = (58555322103 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082P05LogY * q11EdgeS000G020082P05LogP6) / ((1 : Rat) - (q11EdgeS000G020082P05LogY ^ 2))))) + ((q11EdgeS000G020082P05LogUp - q11EdgeS000G020082P05LogDown) / q11EdgeS000G020082P05LogDown)) + ((q11EdgeS000G020082P05LogK : Rat) * L2.hi))) = q11EdgeS000G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082P05LogValue : QI := ⟨((468442576823 : Rat) / 549755813888), ((58555322103 : Rat) / 68719476736)⟩
theorem q11EdgeS000G020082P05LogValue_exact : logI q11EdgeS000G020082P05LogArgument = q11EdgeS000G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P05LogArgument q11EdgeS000G020082P05LogK q11EdgeS000G020082P05LogPositive q11EdgeS000G020082P05LogValue q11EdgeS000G020082P05LogK_exact q11EdgeS000G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05LogArgument = N3.frac (14660664341741531317206961416286146671059369) (6253091169790122195923520700400385006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6253091169790122195923520700400385006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6253091169790122195923520700400385006249999 rfl
  have hInt7 : (0 : Int) * 6253091169790122195923520700400385006250000 < (14660664341741531317206961416286146671059369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14660664341741531317206961416286146671059368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P05LogPositive.lo = N3.frac (468442576823) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082P05LogPositive.hi = N3.frac (58555322103) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G020082P05LogValue.lo = N3.frac (468442576823) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082P05LogValue.hi = N3.frac (58555322103) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468442576823 : Int) * 549755813888 = (468442576823 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082P05LogPositive.lo = q11EdgeS000G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58555322103 : Int) * 68719476736 = (58555322103 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G020082P05LogPositive.hi = q11EdgeS000G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P05AtanMagnitude : Rat := ((3827866264895859217037 : Rat) / 90023329275000000000)
def q11EdgeS000G020082P05AtanReduced : Rat := ((90023329275000000000 : Rat) / 3827866264895859217037)
def q11EdgeS000G020082P05AtanRatio : Rat := ((90023329275000000000 : Rat) / 3827866264895859217037)
def q11EdgeS000G020082P05AtanDown : Rat := ((3232273885 : Rat) / 137438953472)
def q11EdgeS000G020082P05AtanUp : Rat := ((25858191081 : Rat) / 1099511627776)
def q11EdgeS000G020082P05AtanIndex : Nat := 0
theorem q11EdgeS000G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P05AtanArgument = q11EdgeS000G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P05AtanArgument = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt5 : (0 : Int) * 90023329275000000000 ≤ (3827866264895859217037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827866264895859217037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P05AtanMagnitude = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hInt8 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827866264895859217037 : Int) * 90023329275000000000 = (3827866264895859217037 : Int) * 90023329275000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P05AtanArgument = q11EdgeS000G020082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P05AtanMagnitude = q11EdgeS000G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P05AtanMagnitude = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt5 : (1 : Int) * 90023329275000000000 < (3827866264895859217037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3737842935620859217036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (90023329275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 90023329275000000000 * (3827866264895859217037 : Int) = (90023329275000000000 : Int) * 1 * (3827866264895859217037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P05AtanMagnitude) = N3.frac (90023329275000000000) (3827866264895859217037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P05AtanReduced = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hInt14 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (90023329275000000000 : Int) * 3827866264895859217037 = (90023329275000000000 : Int) * 3827866264895859217037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P05AtanMagnitude) = q11EdgeS000G020082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P05AtanIndex_exact : atIdx q11EdgeS000G020082P05AtanReduced = q11EdgeS000G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P05AtanReduced = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827866264895859217037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827866264895859217036 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (90023329275000000000 : Int) * 8 < (1 : Int) * 3827866264895859217037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3107679630695859217036 rfl
  have hBridge13 : q11EdgeS000G020082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P05AtanIndex]
theorem q11EdgeS000G020082P05AtanRatio_exact : (q11EdgeS000G020082P05AtanReduced - (q11EdgeS000G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P05AtanReduced * ((q11EdgeS000G020082P05AtanIndex : Rat) / 4)) = q11EdgeS000G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P05AtanReduced = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((90023329275000000000 : Int) * 1 - (0 : Int) * 3827866264895859217037) * (3827866264895859217037 : Int) = (90023329275000000000 : Int) * 3827866264895859217037 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P05AtanReduced - ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (90023329275000000000) (3827866264895859217037) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90023329275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827866264895859217037 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P05AtanReduced * ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P05AtanReduced * ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (90023329275000000000 : Int) * 1 * (3827866264895859217037 : Int) = (90023329275000000000 : Int) * 3827866264895859217037 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P05AtanReduced - ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P05AtanReduced * ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (90023329275000000000) (3827866264895859217037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P05AtanRatio = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hInt35 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827866264895859217037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (90023329275000000000 : Int) * 3827866264895859217037 = (90023329275000000000 : Int) * 3827866264895859217037 := rfl
  have hBridge38 : ((q11EdgeS000G020082P05AtanReduced - ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P05AtanReduced * ((q11EdgeS000G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P05AtanDown_exact : rdn q11EdgeS000G020082P05AtanRatio = q11EdgeS000G020082P05AtanDown := by
  have hBridge1 : q11EdgeS000G020082P05AtanRatio = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hInt2 : 0 < (3827866264895859217037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25858191080 : Int) * 3827866264895859217037 ≤ (90023329275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2607060007478062570040 rfl
  have hInt4 : (90023329275000000000 : Int) * 1099511627776 < ((25858191080 : Int)+1) * 3827866264895859217037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220806257417796646996 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P05AtanRatio) = N3.frac (25858191080) 1099511627776 := root129_rdn_cert (25858191080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25858191080 : Int) * 137438953472 = (3232273885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P05AtanRatio) = q11EdgeS000G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P05AtanUp_exact : rup q11EdgeS000G020082P05AtanRatio = q11EdgeS000G020082P05AtanUp := by
  have hBridge1 : q11EdgeS000G020082P05AtanRatio = N3.frac (90023329275000000000) (3827866264895859217037) := rfl
  have hInt2 : 0 < (3827866264895859217037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25858191081 : Int)-1) * 3827866264895859217037 < (90023329275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2607060007478062570039 rfl
  have hInt4 : (90023329275000000000 : Int) * 1099511627776 ≤ (25858191081 : Int) * 3827866264895859217037 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220806257417796646997 rfl
  have hBridge5 : (rup q11EdgeS000G020082P05AtanRatio) = N3.frac (25858191081) 1099511627776 := root129_rup_cert (25858191081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P05AtanUp = N3.frac (25858191081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25858191081 : Int) * 1099511627776 = (25858191081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P05AtanRatio) = q11EdgeS000G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P05AtanH0 : Rat := ((1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS000G020082P05AtanH1 : Rat := ((29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551 : Rat) / (693 * 2 ^ 296))
def q11EdgeS000G020082P05AtanH2 : Rat := ((4668966279522239586471108580840990158497973248027738421023247662132797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G020082P05AtanH3 : Rat := ((35309191361121284250486391894263819062030161519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G020082P05AtanH4 : Rat := ((207690096896055512463599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P05AtanP1 : Rat := ((10447594467652993225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G020082P05AtanP2 : Rat := ((109152230160533430898423372301895900625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G020082P05AtanP3 : Rat := ((1140378235957175261211363856247444790274522519638398265625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G020082P05AtanP4 : Rat := ((11914209349018063969998611577763213464899532258851837656119949814179875390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G020082P05AtanP5 : Rat := ((124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G020082P05AtanP6 : Rat := ((1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G020082P05AtanH6_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 6 0 = q11EdgeS000G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P05AtanH5_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 5 1 = q11EdgeS000G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10447594467652993225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH6)) = q11EdgeS000G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 5 0 q11EdgeS000G020082P05AtanH6 q11EdgeS000G020082P05AtanH5 q11EdgeS000G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1a362db4dc689fb : q11EdgeS000G020082P05AtanH4 = N3.frac (207690096896055512463599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanH4_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 4 2 = q11EdgeS000G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH4 = N3.frac (207690096896055512463599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1a362db4dc689fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10447594467652993225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-10447594467652993225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH5) = N3.frac (-10447594467652993225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-10447594467652993225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207690096896055512463599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH5)) = N3.frac (207690096896055512463599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207690096896055512463599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207690096896055512463599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH5)) = q11EdgeS000G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 4 1 q11EdgeS000G020082P05AtanH5 q11EdgeS000G020082P05AtanH4 q11EdgeS000G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac26ee467eb8745b : q11EdgeS000G020082P05AtanH3 = N3.frac (35309191361121284250486391894263819062030161519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanH3_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 3 3 = q11EdgeS000G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH3 = N3.frac (35309191361121284250486391894263819062030161519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ac26ee467eb8745b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH4 = N3.frac (207690096896055512463599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a1a362db4dc689fb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10447594467652993225 : Int) * (207690096896055512463599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2169861907317543672312264230169366206116775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH4) = N3.frac (-2169861907317543672312264230169366206116775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2169861907317543672312264230169366206116775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35309191361121284250486391894263819062030161519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH4)) = N3.frac (35309191361121284250486391894263819062030161519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35309191361121284250486391894263819062030161519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35309191361121284250486391894263819062030161519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH4)) = q11EdgeS000G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 3 2 q11EdgeS000G020082P05AtanH4 q11EdgeS000G020082P05AtanH3 q11EdgeS000G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d77ce2ef91311ffb : q11EdgeS000G020082P05AtanH2 = N3.frac (4668966279522239586471108580840990158497973248027738421023247662132797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanH2_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 2 4 = q11EdgeS000G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH2 = N3.frac (4668966279522239586471108580840990158497973248027738421023247662132797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d77ce2ef91311ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH3 = N3.frac (35309191361121284250486391894263819062030161519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ac26ee467eb8745b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10447594467652993225 : Int) * (35309191361121284250486391894263819062030161519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-368896112321751590990356597032171141932404635483152265590562708775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH3) = N3.frac (-368896112321751590990356597032171141932404635483152265590562708775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-368896112321751590990356597032171141932404635483152265590562708775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4668966279522239586471108580840990158497973248027738421023247662132797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH3)) = N3.frac (4668966279522239586471108580840990158497973248027738421023247662132797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4668966279522239586471108580840990158497973248027738421023247662132797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4668966279522239586471108580840990158497973248027738421023247662132797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH3)) = q11EdgeS000G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 2 3 q11EdgeS000G020082P05AtanH3 q11EdgeS000G020082P05AtanH2 q11EdgeS000G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_308d4d0e15c345ea : q11EdgeS000G020082P05AtanH1 = N3.frac (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanH1_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 1 5 = q11EdgeS000G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH1 = N3.frac (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_308d4d0e15c345ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH2 = N3.frac (4668966279522239586471108580840990158497973248027738421023247662132797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d77ce2ef91311ffb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10447594467652993225 : Int) * (4668966279522239586471108580840990158497973248027738421023247662132797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-9755893254318985811069080150268597309650681942519894259439831310853934729460800898260065 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH2) = N3.frac (-9755893254318985811069080150268597309650681942519894259439831310853934729460800898260065) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-9755893254318985811069080150268597309650681942519894259439831310853934729460800898260065 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH2)) = N3.frac (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH2)) = q11EdgeS000G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 1 4 q11EdgeS000G020082P05AtanH2 q11EdgeS000G020082P05AtanH1 q11EdgeS000G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc29fbfd5926e493 : q11EdgeS000G020082P05AtanH0 = N3.frac (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanH0_exact : hsum (-q11EdgeS000G020082P05AtanDown ^ 2) 0 6 = q11EdgeS000G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge8 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (-10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P05AtanH0 = N3.frac (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fc29fbfd5926e493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P05AtanH1 = N3.frac (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_308d4d0e15c345ea
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10447594467652993225 : Int) * (29399951015074823884689615546260128602870924251609434724299837906243026080603712894624539551 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-307158765574364732436858406258235002313625246591594275156381813179309041058426928091668421885485227562547541975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH1) = N3.frac (-307158765574364732436858406258235002313625246591594275156381813179309041058426928091668421885485227562547541975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-307158765574364732436858406258235002313625246591594275156381813179309041058426928091668421885485227562547541975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH1)) = N3.frac (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P05AtanDown ^ 2)) * q11EdgeS000G020082P05AtanH1)) = q11EdgeS000G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P05AtanDown ^ 2) 0 5 q11EdgeS000G020082P05AtanH1 q11EdgeS000G020082P05AtanH0 q11EdgeS000G020082P05AtanH1_exact hBridge33
theorem q11EdgeS000G020082P05AtanP0_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7041b328e8041532 : q11EdgeS000G020082P05AtanP1 = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP1_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP1 = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7041b328e8041532
  have hBridge2 : q11EdgeS000G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP0 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10447594467652993225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (10447594467652993225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP0 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 0 q11EdgeS000G020082P05AtanP0 q11EdgeS000G020082P05AtanP1 q11EdgeS000G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11fa38067cb7e7be : q11EdgeS000G020082P05AtanP2 = N3.frac (109152230160533430898423372301895900625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP2_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP2 = N3.frac (109152230160533430898423372301895900625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_11fa38067cb7e7be
  have hBridge2 : q11EdgeS000G020082P05AtanP1 = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7041b328e8041532
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10447594467652993225 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (109152230160533430898423372301895900625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP1 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (109152230160533430898423372301895900625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109152230160533430898423372301895900625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (109152230160533430898423372301895900625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP1 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 1 q11EdgeS000G020082P05AtanP1 q11EdgeS000G020082P05AtanP2 q11EdgeS000G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6eec048b501dd801 : q11EdgeS000G020082P05AtanP3 = N3.frac (1140378235957175261211363856247444790274522519638398265625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP3_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP3 = N3.frac (1140378235957175261211363856247444790274522519638398265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6eec048b501dd801
  have hBridge2 : q11EdgeS000G020082P05AtanP2 = N3.frac (109152230160533430898423372301895900625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_11fa38067cb7e7be
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109152230160533430898423372301895900625 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1140378235957175261211363856247444790274522519638398265625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP2 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (1140378235957175261211363856247444790274522519638398265625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140378235957175261211363856247444790274522519638398265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1140378235957175261211363856247444790274522519638398265625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP2 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 2 q11EdgeS000G020082P05AtanP2 q11EdgeS000G020082P05AtanP3 q11EdgeS000G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f6c2ddc3fcea88c5 : q11EdgeS000G020082P05AtanP4 = N3.frac (11914209349018063969998611577763213464899532258851837656119949814179875390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP4_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP4 = N3.frac (11914209349018063969998611577763213464899532258851837656119949814179875390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6c2ddc3fcea88c5
  have hBridge2 : q11EdgeS000G020082P05AtanP3 = N3.frac (1140378235957175261211363856247444790274522519638398265625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6eec048b501dd801
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140378235957175261211363856247444790274522519638398265625 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (11914209349018063969998611577763213464899532258851837656119949814179875390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP3 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (11914209349018063969998611577763213464899532258851837656119949814179875390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11914209349018063969998611577763213464899532258851837656119949814179875390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (11914209349018063969998611577763213464899532258851837656119949814179875390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP3 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 3 q11EdgeS000G020082P05AtanP3 q11EdgeS000G020082P05AtanP4 q11EdgeS000G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_258f2d016c1bdb86 : q11EdgeS000G020082P05AtanP5 = N3.frac (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP5_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP5 = N3.frac (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_258f2d016c1bdb86
  have hBridge2 : q11EdgeS000G020082P05AtanP4 = N3.frac (11914209349018063969998611577763213464899532258851837656119949814179875390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f6c2ddc3fcea88c5
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11914209349018063969998611577763213464899532258851837656119949814179875390625 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP4 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP4 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 4 q11EdgeS000G020082P05AtanP4 q11EdgeS000G020082P05AtanP5 q11EdgeS000G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93bc9b368a09c82e : q11EdgeS000G020082P05AtanP6 = N3.frac (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanP6_exact : (q11EdgeS000G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P05AtanP6 = N3.frac (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_93bc9b368a09c82e
  have hBridge2 : q11EdgeS000G020082P05AtanP5 = N3.frac (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_258f2d016c1bdb86
  have hBridge3 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3232273885 : Int) * (3232273885 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (10447594467652993225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P05AtanDown ^ 2) = (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanDown) := pow_two q11EdgeS000G020082P05AtanDown
  have hBridge10 : (q11EdgeS000G020082P05AtanDown ^ 2) = N3.frac (10447594467652993225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124474827681260695002150004492546785851710190985276640739560232635189551289842681233297353515625 : Int) * (10447594467652993225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P05AtanP5 * (q11EdgeS000G020082P05AtanDown ^ 2)) = N3.frac (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P05AtanP5 * (q11EdgeS000G020082P05AtanDown ^ 2)) = q11EdgeS000G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P05AtanDown ^ 2) 5 q11EdgeS000G020082P05AtanP5 q11EdgeS000G020082P05AtanP6 q11EdgeS000G020082P05AtanP5_exact hBridge19
def q11EdgeS000G020082P05AtanSeries : QI := ⟨((1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Rat) / (9009 * 2 ^ 481)), ((1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G020082P05AtanShifted : QI := ⟨((1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Rat) / (9009 * 2 ^ 481)), ((1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G020082P05AtanPositive : QI := ⟨((8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G020082P05AtanValue : QI := ⟨((1701255400827 : Rat) / 1099511627776), ((1701255400829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9bbdfa132a0715a4 : q11EdgeS000G020082P05AtanSeries.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_040372ed9a2a9f7e : q11EdgeS000G020082P05AtanSeries.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanSeries_exact : atser q11EdgeS000G020082P05AtanRatio = q11EdgeS000G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P05AtanRatio q11EdgeS000G020082P05AtanDown q11EdgeS000G020082P05AtanUp q11EdgeS000G020082P05AtanH0 q11EdgeS000G020082P05AtanP6 q11EdgeS000G020082P05AtanSeries
    q11EdgeS000G020082P05AtanDown_exact q11EdgeS000G020082P05AtanUp_exact q11EdgeS000G020082P05AtanH0_exact q11EdgeS000G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05AtanDown = N3.frac (3232273885) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G020082P05AtanUp = N3.frac (25858191081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P05AtanH0 = N3.frac (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fc29fbfd5926e493
  have hBridge7 : q11EdgeS000G020082P05AtanP6 = N3.frac (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_93bc9b368a09c82e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3232273885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3232273885 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3232273885 : Int) * (1666293811333386456441231036454552578408346733300317252214599924897165245869071392023939979199894699042395533346857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (5385917971110022071767681116383533288548714012071675316548209752968068534752203589639578489575262830464669590277692527929445 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) = N3.frac (5385917971110022071767681116383533288548714012071675316548209752968068534752203589639578489575262830464669590277692527929445) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3232273885 : Int) * (1300462521044798895847942633335552255970313887981982119631817995646331006942175783336499448916764564303008056640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) = N3.frac (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat)) = N3.frac (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5385917971110022071767681116383533288548714012071675316548209752968068534752203589639578489575262830464669590277692527929445 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) - ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat))) = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5385917971110022071767681116383533288548714012071675316548209752968068534752203589639578489575262830464669590277692527929445 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4203451045194366386126139904708635999025680915376976155822871122400679409804948489557985336050549639890016168424093017578125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1322582482325273018251324871652107954183451417621741028753104295374566809861923148091018714701660520277131806399839837793012484992082578023836934065 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) + ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat))) = N3.frac (1322582482325273018251324871652107954183451417621741028753104295374566809861923148091018714701660520277131806399839837793012484992082578023836934065) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25858191081 : Int) * 137438953472 - (3232273885 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G020082P05AtanUp - q11EdgeS000G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1322582482325273018251324871652107954183451417621741028753104295374566809861923148091018714701660520277131806399839837793012484992082578023836934065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) + ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P05AtanUp - q11EdgeS000G020082P05AtanDown)) = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P05AtanSeries.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9bbdfa132a0715a4
  have hBridge52 : q11EdgeS000G020082P05AtanSeries.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_040372ed9a2a9f7e
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) - ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat))) = q11EdgeS000G020082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanH0) + ((q11EdgeS000G020082P05AtanDown * q11EdgeS000G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P05AtanUp - q11EdgeS000G020082P05AtanDown)) = q11EdgeS000G020082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f66defd7a4e2e2ff : q11EdgeS000G020082P05AtanShifted.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01893dd4e6e56b99 : q11EdgeS000G020082P05AtanShifted.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanShifted_exact : atanS q11EdgeS000G020082P05AtanReduced = q11EdgeS000G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P05AtanReduced q11EdgeS000G020082P05AtanRatio q11EdgeS000G020082P05AtanIndex q11EdgeS000G020082P05AtanSeries q11EdgeS000G020082P05AtanShifted
    q11EdgeS000G020082P05AtanIndex_exact q11EdgeS000G020082P05AtanRatio_exact q11EdgeS000G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05AtanSeries.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9bbdfa132a0715a4
  have hBridge5 : q11EdgeS000G020082P05AtanSeries.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_040372ed9a2a9f7e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P05AtanSeries.lo) = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P05AtanSeries.hi) = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P05AtanShifted.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f66defd7a4e2e2ff
  have hBridge17 : q11EdgeS000G020082P05AtanShifted.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01893dd4e6e56b99
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P05AtanSeries.lo) = q11EdgeS000G020082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P05AtanSeries.hi) = q11EdgeS000G020082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5c2db728ad132af : q11EdgeS000G020082P05AtanPositive.lo = N3.frac (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1dd65a15cf9c3ab : q11EdgeS000G020082P05AtanPositive.hi = N3.frac (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P05AtanPositive_exact : atanP q11EdgeS000G020082P05AtanMagnitude = q11EdgeS000G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P05AtanMagnitude q11EdgeS000G020082P05AtanReduced q11EdgeS000G020082P05AtanShifted q11EdgeS000G020082P05AtanPositive
    q11EdgeS000G020082P05AtanReduced_exact q11EdgeS000G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05AtanMagnitude = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt7 : (1 : Int) * 90023329275000000000 < (3827866264895859217037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3737842935620859217036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P05AtanShifted.lo = N3.frac (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f66defd7a4e2e2ff
  have hBridge24 : q11EdgeS000G020082P05AtanShifted.hi = N3.frac (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01893dd4e6e56b99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1322582482376429971901161766003349033755818861762303177334604673539222631771441736736437479477017201338696618604034443708253516218670181352525914033 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P05AtanShifted.hi) = N3.frac (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1322582482325273018245498888503468562372280587713814859258454701625854320909952648715371373039670861670604438724073775992124922582646785101473652815 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P05AtanShifted.lo) = N3.frac (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P05AtanPositive.lo = N3.frac (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5c2db728ad132af
  have hBridge46 : q11EdgeS000G020082P05AtanPositive.hi = N3.frac (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1dd65a15cf9c3ab
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P05AtanShifted.hi) = q11EdgeS000G020082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P05AtanShifted.lo) = q11EdgeS000G020082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P05AtanValue_exact : atanI q11EdgeS000G020082P05AtanArgument = q11EdgeS000G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P05AtanArgument q11EdgeS000G020082P05AtanMagnitude q11EdgeS000G020082P05AtanPositive q11EdgeS000G020082P05AtanValue
    q11EdgeS000G020082P05AtanMagnitude_exact q11EdgeS000G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05AtanArgument = N3.frac (3827866264895859217037) (90023329275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (90023329275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90023329274999999999 rfl
  have hInt7 : (0 : Int) * 90023329275000000000 ≤ (3827866264895859217037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827866264895859217037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P05AtanPositive.lo = N3.frac (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e5c2db728ad132af
  have hBridge10 : q11EdgeS000G020082P05AtanPositive.hi = N3.frac (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c1dd65a15cf9c3ab
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701255400827 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3781520130250774788966103726570048113995796852466561731719119848360067833200244295939956273261009028077993323793092040144587473749628168274803257393967892858404864 rfl
  have hInt13 : (8299927109401473015684645534885282005352400095665547034066032108651543667875233524673083331828771098756604456724932638898743900682931787518692442525333969440356639 : Int) * 1099511627776 < ((1701255400827 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1582675252782362344158592898797428396717612698632972321719094463099468527545618373368484446820129424104562985424885915800444801048709417617753542606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P05AtanPositive.lo) = N3.frac (1701255400827) 1099511627776 := root129_rdn_cert (1701255400827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701255400829 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3781520160351649386109215724297900506868996725188459165986085218345181603710192360805916164504193398640471277458177841553430753407666432496684763411404597911093247 rfl
  have hInt17 : (8299927109406351722992165562465338025279301566658641923760345270366675004263095781535124409098098169410971003041551621156388306225377057952852977321757603170600673 : Int) * 1099511627776 ≤ (1701255400829 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1582675222681487747015480901069576003844412825911074887452129093114354757035670308502524555576945053542085031759800114391601521390671153395872036588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G020082P05AtanPositive.hi) = N3.frac (1701255400829) 1099511627776 := root129_rup_cert (1701255400829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P05AtanValue.lo = N3.frac (1701255400827) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P05AtanValue.hi = N3.frac (1701255400829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701255400827 : Int) * 1099511627776 = (1701255400827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P05AtanPositive.lo) = q11EdgeS000G020082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701255400829 : Int) * 1099511627776 = (1701255400829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P05AtanPositive.hi) = q11EdgeS000G020082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P05 : EV := ⟨⟨((-904774385093 : Rat) / 1099511627776), ((-452387192545 : Rat) / 549755813888)⟩, ⟨((468442576823 : Rat) / 1099511627776), ((58555322103 : Rat) / 137438953472)⟩, ⟨((1701255400827 : Rat) / 1099511627776), ((1701255400829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P05AtU_exact : edge q11EdgeS000G020082P05U q11EdgeS000G020082Y = q11EdgeS000G020082P05 := by
  refine q11Edge082_exact q11EdgeS000G020082P05U q11EdgeS000G020082Y q11EdgeS000G020082P05LogArgument q11EdgeS000G020082P05AtanArgument q11EdgeS000G020082P05LogValue q11EdgeS000G020082P05AtanValue q11EdgeS000G020082P05
    q11EdgeS000G020082P05LogArgument_exact q11EdgeS000G020082P05AtanArgument_exact q11EdgeS000G020082P05LogValue_exact q11EdgeS000G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P05U = N3.frac (3827866264895859217037) (2500618157534277002500) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (2500618157534277002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500618157534277002499 rfl
  have hInt18 : (0 : Int) * 2500618157534277002500 ≤ (3827866264895859217037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827866264895859217037 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P05LogValue.lo = N3.frac (468442576823) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082P05LogValue.hi = N3.frac (58555322103) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468442576823 : Int) * (1099511627776 : Int) = (468442576823 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) = N3.frac (468442576823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (58555322103 : Int) * (137438953472 : Int) = (58555322103 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) = N3.frac (58555322103) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P05AtanValue.lo = N3.frac (1701255400827) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P05AtanValue.hi = N3.frac (1701255400829) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468442576823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631069050953 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631069050953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94808922097818445018415759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827866264895859217037 : Int) * (-631069050953 : Int) * (94808922097818445018415759360000 : Int) = (-83298204515959819843966801334009 : Int) * 2500618157534277002500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (-83298204515959819843966801334009) (94808922097818445018415759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1701255400827 : Int) * (8592058565114796579793928192 : Int) = (478602109779753525970078125 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.lo) = N3.frac (478602109779753525970078125) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94808922097818445018415759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749458740836734905534057021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-83298204515959819843966801334009 : Int) * 8592058565114796579793928192 + (478602109779753525970078125 : Int) * 94808922097818445018415759360000) * (2749458740836734905534057021440000 : Int) = (-2262495255833313647164612238686261 : Int) * 94808922097818445018415759360000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.lo)) = N3.frac (-2262495255833313647164612238686261) (2749458740836734905534057021440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((58555322103 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-78883631369 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-78883631369) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500618157534277002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (9288711962286266572750192640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827866264895859217037 : Int) * (-78883631369 : Int) * (9288711962286266572750192640000 : Int) = (-8160972739726374693277504660369 : Int) * 2500618157534277002500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (-8160972739726374693277504660369) (9288711962286266572750192640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1701255400829 : Int) * (8592058565114796579793928192 : Int) = (478602109780316171778046875 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.hi) = N3.frac (478602109780316171778046875) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9288711962286266572750192640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343682342604591863191757127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8160972739726374693277504660369 : Int) * 8592058565114796579793928192 + (478602109780316171778046875 : Int) * 9288711962286266572750192640000) * (343682342604591863191757127680000 : Int) = (-282811906978663216780145797433653 : Int) * 9288711962286266572750192640000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.hi)) = N3.frac (-282811906978663216780145797433653) (343682342604591863191757127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749458740836734905534057021440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-904774385093 : Int) * 2749458740836734905534057021440000 ≤ (-2262495255833313647164612238686261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2366624938507754761192845516734464 rfl
  have hInt80 : (-2262495255833313647164612238686261 : Int) * 1099511627776 < ((-904774385093 : Int)+1) * 2749458740836734905534057021440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382833802328980144341211504705535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.lo))) = N3.frac (-904774385093) 1099511627776 := root129_rdn_cert (-904774385093 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343682342604591863191757127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-904774385090 : Int)-1) * 343682342604591863191757127680000 < (-282811906978663216780145797433653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159306789909588561607002026934271 rfl
  have hInt84 : (-282811906978663216780145797433653 : Int) * 1099511627776 ≤ (-904774385090 : Int) * 343682342604591863191757127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184375552695003301584755100745728 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.hi))) = N3.frac (-904774385090) 1099511627776 := root129_rup_cert (-904774385090 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P05.g.lo = N3.frac (-904774385093) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-904774385093 : Int) * 1099511627776 = (-904774385093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.lo))) = q11EdgeS000G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P05.g.hi = N3.frac (-452387192545) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-904774385090 : Int) * 549755813888 = (-452387192545 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P05AtanValue.hi))) = q11EdgeS000G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P05.l.lo = N3.frac (468442576823) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468442576823 : Int) * 1099511627776 = (468442576823 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.lo) = q11EdgeS000G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P05.l.hi = N3.frac (58555322103) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (58555322103 : Int) * 137438953472 = (58555322103 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P05LogValue.hi) = q11EdgeS000G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P05.a.lo = N3.frac (1701255400827) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701255400827 : Int) * 1099511627776 = (1701255400827 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P05AtanValue.lo = q11EdgeS000G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P05.a.hi = N3.frac (1701255400829) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701255400829 : Int) * 1099511627776 = (1701255400829 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P05AtanValue.hi = q11EdgeS000G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P05_exact : edge (q11EdgeS000G020082X - pinnedEdge 5) q11EdgeS000G020082Y = q11EdgeS000G020082P05 := by
  rw [q11EdgeS000G020082P05U_exact]
  exact q11EdgeS000G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
