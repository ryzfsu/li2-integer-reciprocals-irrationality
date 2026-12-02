/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P05U : Rat := ((956916791604148179053 : Rat) / 625203090514876922500)
def q11EdgeS000G023082P05LogArgument : Rat := ((916355387909643048242181630099055747976809 : Rat) / 390878904389353386098479295323071006250000)
def q11EdgeS000G023082P05AtanArgument : Rat := ((956916791604148179053 : Rat) / 25800035962500000000)
theorem q11EdgeS000G023082P05U_exact : q11EdgeS000G023082X - pinnedEdge 5 = q11EdgeS000G023082P05U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (28 : Int) * 1250406181029753845000) * (625203090514876922500 : Int) = (956916791604148179053 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 5) = N3.frac (956916791604148179053) (625203090514876922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P05U = N3.frac (956916791604148179053) (625203090514876922500) := rfl
  have hInt9 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956916791604148179053 : Int) * 625203090514876922500 = (956916791604148179053 : Int) * 625203090514876922500 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 5) = q11EdgeS000G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P05LogArgument_exact : q11EdgeS000G023082P05U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P05LogArgument := by
  have hBridge1 : q11EdgeS000G023082P05U = N3.frac (956916791604148179053) (625203090514876922500) := rfl
  have hInt2 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956916791604148179053 : Int) * (956916791604148179053 : Int) * (390878904389353386098479295323071006250000 : Int) = (915689746053976754940775380099055747976809 : Int) * 625203090514876922500 * 625203090514876922500 := rfl
  have hBridge6 : (q11EdgeS000G023082P05U * q11EdgeS000G023082P05U) = N3.frac (915689746053976754940775380099055747976809) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05U ^ 2) = (q11EdgeS000G023082P05U * q11EdgeS000G023082P05U) := pow_two q11EdgeS000G023082P05U
  have hBridge8 : (q11EdgeS000G023082P05U ^ 2) = N3.frac (915689746053976754940775380099055747976809) (390878904389353386098479295323071006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915689746053976754940775380099055747976809 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 390878904389353386098479295323071006250000) * (390878904389353386098479295323071006250000 : Int) = (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P05U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P05LogArgument = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := rfl
  have hInt23 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 = (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P05U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P05AtanArgument_exact : q11EdgeS000G023082P05U / q11EdgeS000G023082Y = q11EdgeS000G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P05U = N3.frac (956916791604148179053) (625203090514876922500) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956916791604148179053 : Int) * 250081236205950769 * (25800035962500000000 : Int) = (956916791604148179053 : Int) * 625203090514876922500 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P05U / q11EdgeS000G023082Y) = N3.frac (956916791604148179053) (25800035962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P05AtanArgument = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hInt10 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956916791604148179053 : Int) * 25800035962500000000 = (956916791604148179053 : Int) * 25800035962500000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P05U / q11EdgeS000G023082Y) = q11EdgeS000G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P05LogK : Int := 1
def q11EdgeS000G023082P05LogDown : Rat := ((322204457975 : Rat) / 274877906944)
def q11EdgeS000G023082P05LogUp : Rat := ((1288817831901 : Rat) / 1099511627776)
def q11EdgeS000G023082P05LogY : Rat := ((47326551031 : Rat) / 597082364919)
theorem q11EdgeS000G023082P05LogK_exact : logRed q11EdgeS000G023082P05LogArgument = q11EdgeS000G023082P05LogK := by
  have hBridge1 : q11EdgeS000G023082P05LogArgument = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := rfl
  have hInt2 : (390878904389353386098479295323071006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-144523977685050608833457503218779836553911 : Int) * 916355387909643048242181630099055747976809 + (338814206002559524195551831579841299959345 : Int) * 390878904389353386098479295323071006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P05LogArgument.num = (916355387909643048242181630099055747976809 : Int) ∧ q11EdgeS000G023082P05LogArgument.den = (390878904389353386098479295323071006250000 : Nat) := N3.canonical hInt2 (-144523977685050608833457503218779836553911) (338814206002559524195551831579841299959345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916355387909643048242181630099055747976809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916355387909643048242181630099055747976809 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916355387909643048242181630099055747976809 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390878904389353386098479295323071006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390878904389353386098479295323071006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390878904389353386098479295323071006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781757808778706772196958590646142012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916355387909643048242181630099055747976809 : Int) * 1 * (781757808778706772196958590646142012500000 : Int) = (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P05LogArgument / pow2z (1 : Int)) = N3.frac (916355387909643048242181630099055747976809) (781757808778706772196958590646142012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781757808778706772196958590646142012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781757808778706772196958590646142012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916355387909643048242181630099055747976809 : Int) * 3 ≤ (4 : Int) * 781757808778706772196958590646142012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377965071385897944061289472287400806069573 rfl
  have hBridge42 : (q11EdgeS000G023082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781757808778706772196958590646142012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781757808778706772196958590646142012499999 rfl
  have hInt45 : (2 : Int) * 781757808778706772196958590646142012500000 ≤ (916355387909643048242181630099055747976809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185550546171515600332627709004883218930427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916355387909643048242181630099055747976809 : Int) - (Nat.log2 390878904389353386098479295323071006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G023082P05LogDown_exact : rdn (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK) = q11EdgeS000G023082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogArgument = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := rfl
  have hInt10 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781757808778706772196958590646142012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916355387909643048242181630099055747976809 : Int) * 1 * (781757808778706772196958590646142012500000 : Int) = (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK) = N3.frac (916355387909643048242181630099055747976809) (781757808778706772196958590646142012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781757808778706772196958590646142012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288817831900 : Int) * 781757808778706772196958590646142012500000 ≤ (916355387909643048242181630099055747976809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771888951152249005017532928797783538246784 rfl
  have hInt18 : (916355387909643048242181630099055747976809 : Int) * 1099511627776 < ((1288817831900 : Int)+1) * 781757808778706772196958590646142012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9868857626457767179425661848358474253215 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK)) = N3.frac (1288817831900) 1099511627776 := root129_rdn_cert (1288817831900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P05LogDown = N3.frac (322204457975) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288817831900 : Int) * 274877906944 = (322204457975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK)) = q11EdgeS000G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P05LogUp_exact : rup (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK) = q11EdgeS000G023082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogArgument = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := rfl
  have hInt10 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781757808778706772196958590646142012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916355387909643048242181630099055747976809 : Int) * 1 * (781757808778706772196958590646142012500000 : Int) = (916355387909643048242181630099055747976809 : Int) * 390878904389353386098479295323071006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK) = N3.frac (916355387909643048242181630099055747976809) (781757808778706772196958590646142012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781757808778706772196958590646142012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288817831901 : Int)-1) * 781757808778706772196958590646142012500000 < (916355387909643048242181630099055747976809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771888951152249005017532928797783538246783 rfl
  have hInt18 : (916355387909643048242181630099055747976809 : Int) * 1099511627776 ≤ (1288817831901 : Int) * 781757808778706772196958590646142012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9868857626457767179425661848358474253216 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK)) = N3.frac (1288817831901) 1099511627776 := root129_rup_cert (1288817831901 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P05LogUp = N3.frac (1288817831901) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288817831901 : Int) * 1099511627776 = (1288817831901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P05LogArgument / pow2z q11EdgeS000G023082P05LogK)) = q11EdgeS000G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P05LogY_exact : logCoordinate q11EdgeS000G023082P05LogDown = q11EdgeS000G023082P05LogY := by
  have hBridge1 : q11EdgeS000G023082P05LogDown = N3.frac (322204457975) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((322204457975 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47326551031 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P05LogDown - (1 : Rat)) = N3.frac (47326551031) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((322204457975 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (597082364919 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P05LogDown + (1 : Rat)) = N3.frac (597082364919) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47326551031 : Int) * 274877906944 * (597082364919 : Int) = (47326551031 : Int) * 274877906944 * (597082364919 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P05LogDown - (1 : Rat)) / (q11EdgeS000G023082P05LogDown + (1 : Rat))) = N3.frac (47326551031) (597082364919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P05LogDown = ((q11EdgeS000G023082P05LogDown - (1 : Rat)) / (q11EdgeS000G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P05LogDown = N3.frac (47326551031) (597082364919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt23 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47326551031 : Int) * 597082364919 = (47326551031 : Int) * 597082364919 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P05LogDown = q11EdgeS000G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P05LogH0 : Rat := ((2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812 : Rat) / 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385)
def q11EdgeS000G023082P05LogH1 : Rat := ((2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707 : Rat) / 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785)
def q11EdgeS000G023082P05LogH2 : Rat := ((3504695542217217450905729910006877774467946867114453135021326458146397792 : Rat) / 17444808056250073856418919670444034926985762279195462795880637334623395185)
def q11EdgeS000G023082P05LogH3 : Rat := ((1404939180257274786639492383271689332254496266391 : Rat) / 9786506803810689555196820050838391655110771377517)
def q11EdgeS000G023082P05LogH4 : Rat := ((437971008595814813900980 : Rat) / 3921580855469924700642171)
def q11EdgeS000G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P05LogP1 : Rat := ((2239802432489847162961 : Rat) / 356507350497265881876561)
def q11EdgeS000G023082P05LogP2 : Rat := ((5016714936587436358056646485364940490287521 : Rat) / 127097490958580383833724935725173917598841186721)
def q11EdgeS000G023082P05LogP3 : Rat := ((11236450318076689314491928310594836573866989820953010537031709681 : Rat) / 45311189756493698328360830312841649161001979945962241028261395674346481)
def q11EdgeS000G023082P05LogP4 : Rat := ((25167428754979485599169526189171261310868909779533983835328146969478666209333248325441 : Rat) / 16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841)
def q11EdgeS000G023082P05LogP5 : Rat := ((56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801 : Rat) / 5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801)
def q11EdgeS000G023082P05LogP6 : Rat := ((126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761 : Rat) / 2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361)
theorem q11EdgeS000G023082P05LogH6_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 6 0 = q11EdgeS000G023082P05LogH6 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P05LogH5_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 5 1 = q11EdgeS000G023082P05LogH5 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356507350497265881876561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH6)) = q11EdgeS000G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 5 0 q11EdgeS000G023082P05LogH6 q11EdgeS000G023082P05LogH5 q11EdgeS000G023082P05LogH6_exact hBridge32
theorem q11EdgeS000G023082P05LogH4_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 4 2 = q11EdgeS000G023082P05LogH4 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH4 = N3.frac (437971008595814813900980) (3921580855469924700642171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (1 : Int) * (3921580855469924700642171 : Int) = (2239802432489847162961 : Int) * 356507350497265881876561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH5) = N3.frac (2239802432489847162961) (3921580855469924700642171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3921580855469924700642171 + (2239802432489847162961 : Int) * 9) * (3921580855469924700642171 : Int) = (437971008595814813900980 : Int) * 9 * 3921580855469924700642171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH5)) = N3.frac (437971008595814813900980) (3921580855469924700642171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (437971008595814813900980 : Int) * 3921580855469924700642171 = (437971008595814813900980 : Int) * 3921580855469924700642171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH5)) = q11EdgeS000G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 4 1 q11EdgeS000G023082P05LogH5 q11EdgeS000G023082P05LogH4 q11EdgeS000G023082P05LogH5_exact hBridge32
theorem q11EdgeS000G023082P05LogH3_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 3 3 = q11EdgeS000G023082P05LogH3 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH3 = N3.frac (1404939180257274786639492383271689332254496266391) (9786506803810689555196820050838391655110771377517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH4 = N3.frac (437971008595814813900980) (3921580855469924700642171) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3921580855469924700642171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1398072400544384222170974292976913093587253053931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (437971008595814813900980 : Int) * (1398072400544384222170974292976913093587253053931 : Int) = (980968530412937781216870042110891238177601780 : Int) * 356507350497265881876561 * 3921580855469924700642171 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH4) = N3.frac (980968530412937781216870042110891238177601780) (1398072400544384222170974292976913093587253053931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1398072400544384222170974292976913093587253053931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9786506803810689555196820050838391655110771377517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1398072400544384222170974292976913093587253053931 + (980968530412937781216870042110891238177601780 : Int) * 7) * (9786506803810689555196820050838391655110771377517 : Int) = (1404939180257274786639492383271689332254496266391 : Int) * 7 * 1398072400544384222170974292976913093587253053931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH4)) = N3.frac (1404939180257274786639492383271689332254496266391) (9786506803810689555196820050838391655110771377517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9786506803810689555196820050838391655110771377517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9786506803810689555196820050838391655110771377517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1404939180257274786639492383271689332254496266391 : Int) * 9786506803810689555196820050838391655110771377517 = (1404939180257274786639492383271689332254496266391 : Int) * 9786506803810689555196820050838391655110771377517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH4)) = q11EdgeS000G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 3 2 q11EdgeS000G023082P05LogH4 q11EdgeS000G023082P05LogH3 q11EdgeS000G023082P05LogH4_exact hBridge32
theorem q11EdgeS000G023082P05LogH2_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 2 4 = q11EdgeS000G023082P05LogH2 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH2 = N3.frac (3504695542217217450905729910006877774467946867114453135021326458146397792) (17444808056250073856418919670444034926985762279195462795880637334623395185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH3 = N3.frac (1404939180257274786639492383271689332254496266391) (9786506803810689555196820050838391655110771377517) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9786506803810689555196820050838391655110771377517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3488961611250014771283783934088806985397152455839092559176127466924679037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (1404939180257274786639492383271689332254496266391 : Int) * (3488961611250014771283783934088806985397152455839092559176127466924679037 : Int) = (3146786193440535924389195183614157814158882255072115169039798244343751 : Int) * 356507350497265881876561 * 9786506803810689555196820050838391655110771377517 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH3) = N3.frac (3146786193440535924389195183614157814158882255072115169039798244343751) (3488961611250014771283783934088806985397152455839092559176127466924679037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3488961611250014771283783934088806985397152455839092559176127466924679037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17444808056250073856418919670444034926985762279195462795880637334623395185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3488961611250014771283783934088806985397152455839092559176127466924679037 + (3146786193440535924389195183614157814158882255072115169039798244343751 : Int) * 5) * (17444808056250073856418919670444034926985762279195462795880637334623395185 : Int) = (3504695542217217450905729910006877774467946867114453135021326458146397792 : Int) * 5 * 3488961611250014771283783934088806985397152455839092559176127466924679037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH3)) = N3.frac (3504695542217217450905729910006877774467946867114453135021326458146397792) (17444808056250073856418919670444034926985762279195462795880637334623395185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17444808056250073856418919670444034926985762279195462795880637334623395185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17444808056250073856418919670444034926985762279195462795880637334623395185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3504695542217217450905729910006877774467946867114453135021326458146397792 : Int) * 17444808056250073856418919670444034926985762279195462795880637334623395185 = (3504695542217217450905729910006877774467946867114453135021326458146397792 : Int) * 17444808056250073856418919670444034926985762279195462795880637334623395185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH3)) = q11EdgeS000G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 2 3 q11EdgeS000G023082P05LogH3 q11EdgeS000G023082P05LogH2 q11EdgeS000G023082P05LogH3_exact hBridge32
theorem q11EdgeS000G023082P05LogH1_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 1 5 = q11EdgeS000G023082P05LogH1 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH1 = N3.frac (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707) (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH2 = N3.frac (3504695542217217450905729910006877774467946867114453135021326458146397792) (17444808056250073856418919670444034926985762279195462795880637334623395185) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17444808056250073856418919670444034926985762279195462795880637334623395185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (3504695542217217450905729910006877774467946867114453135021326458146397792 : Int) * (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) = (7849825600594447487208662027102338072255845820830342328257294309491437024315049609212954582112 : Int) * 356507350497265881876561 * 17444808056250073856418919670444034926985762279195462795880637334623395185 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH2) = N3.frac (7849825600594447487208662027102338072255845820830342328257294309491437024315049609212954582112) (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 + (7849825600594447487208662027102338072255845820830342328257294309491437024315049609212954582112 : Int) * 3) * (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) = (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707 : Int) * 3 * 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH2)) = N3.frac (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707) (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707 : Int) * 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 = (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707 : Int) * 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH2)) = q11EdgeS000G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 1 4 q11EdgeS000G023082P05LogH2 q11EdgeS000G023082P05LogH1 q11EdgeS000G023082P05LogH2_exact hBridge32
theorem q11EdgeS000G023082P05LogH0_exact : hsum (q11EdgeS000G023082P05LogY ^ 2) 0 6 = q11EdgeS000G023082P05LogH0 := by
  have hBridge1 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt2 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge6 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge8 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P05LogH0 = N3.frac (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812) (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P05LogH1 = N3.frac (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707) (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785) := rfl
  have hInt19 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2239802432489847162961 : Int) * (2080917258956285324192114818258675271330637489918288351407345121005428845114325550460879918501707 : Int) * (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) = (4660843538420393066467724139133766460875401929916837404595462013337315631671532253620424618912301808845182067785674427 : Int) * 356507350497265881876561 * 6219202300067072630114718468694718799775144932292374027237263480087812224270031502555000891758785 := rfl
  have hBridge23 : ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH1) = N3.frac (4660843538420393066467724139133766460875401929916837404595462013337315631671532253620424618912301808845182067785674427) (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 + (4660843538420393066467724139133766460875401929916837404595462013337315631671532253620424618912301808845182067785674427 : Int) * 1) * (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) = (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812 : Int) * 1 * 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH1)) = N3.frac (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812) (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812 : Int) * 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 = (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812 : Int) * 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P05LogY ^ 2) * q11EdgeS000G023082P05LogH1)) = q11EdgeS000G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 0 5 q11EdgeS000G023082P05LogH1 q11EdgeS000G023082P05LogH0 q11EdgeS000G023082P05LogH1_exact hBridge32
theorem q11EdgeS000G023082P05LogP0_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P05LogP0 := by
  have hBridge1 : q11EdgeS000G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P05LogP1_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P05LogP1 := by
  have hBridge1 : q11EdgeS000G023082P05LogP1 = N3.frac (2239802432489847162961) (356507350497265881876561) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2239802432489847162961 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 1 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP0 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2239802432489847162961 : Int) * 356507350497265881876561 = (2239802432489847162961 : Int) * 356507350497265881876561 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP0 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 0 q11EdgeS000G023082P05LogP0 q11EdgeS000G023082P05LogP1 q11EdgeS000G023082P05LogP0_exact hBridge19
theorem q11EdgeS000G023082P05LogP2_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P05LogP2 := by
  have hBridge1 : q11EdgeS000G023082P05LogP2 = N3.frac (5016714936587436358056646485364940490287521) (127097490958580383833724935725173917598841186721) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP1 = N3.frac (2239802432489847162961) (356507350497265881876561) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127097490958580383833724935725173917598841186721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2239802432489847162961 : Int) * (2239802432489847162961 : Int) * (127097490958580383833724935725173917598841186721 : Int) = (5016714936587436358056646485364940490287521 : Int) * 356507350497265881876561 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP1 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (5016714936587436358056646485364940490287521) (127097490958580383833724935725173917598841186721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127097490958580383833724935725173917598841186721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127097490958580383833724935725173917598841186721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5016714936587436358056646485364940490287521 : Int) * 127097490958580383833724935725173917598841186721 = (5016714936587436358056646485364940490287521 : Int) * 127097490958580383833724935725173917598841186721 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP1 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 1 q11EdgeS000G023082P05LogP1 q11EdgeS000G023082P05LogP2 q11EdgeS000G023082P05LogP1_exact hBridge19
theorem q11EdgeS000G023082P05LogP3_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P05LogP3 := by
  have hBridge1 : q11EdgeS000G023082P05LogP3 = N3.frac (11236450318076689314491928310594836573866989820953010537031709681) (45311189756493698328360830312841649161001979945962241028261395674346481) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP2 = N3.frac (5016714936587436358056646485364940490287521) (127097490958580383833724935725173917598841186721) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (127097490958580383833724935725173917598841186721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45311189756493698328360830312841649161001979945962241028261395674346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5016714936587436358056646485364940490287521 : Int) * (2239802432489847162961 : Int) * (45311189756493698328360830312841649161001979945962241028261395674346481 : Int) = (11236450318076689314491928310594836573866989820953010537031709681 : Int) * 127097490958580383833724935725173917598841186721 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP2 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (11236450318076689314491928310594836573866989820953010537031709681) (45311189756493698328360830312841649161001979945962241028261395674346481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45311189756493698328360830312841649161001979945962241028261395674346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45311189756493698328360830312841649161001979945962241028261395674346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11236450318076689314491928310594836573866989820953010537031709681 : Int) * 45311189756493698328360830312841649161001979945962241028261395674346481 = (11236450318076689314491928310594836573866989820953010537031709681 : Int) * 45311189756493698328360830312841649161001979945962241028261395674346481 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP2 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 2 q11EdgeS000G023082P05LogP2 q11EdgeS000G023082P05LogP3 q11EdgeS000G023082P05LogP2_exact hBridge19
theorem q11EdgeS000G023082P05LogP4_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P05LogP4 := by
  have hBridge1 : q11EdgeS000G023082P05LogP4 = N3.frac (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441) (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP3 = N3.frac (11236450318076689314491928310594836573866989820953010537031709681) (45311189756493698328360830312841649161001979945962241028261395674346481) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (45311189756493698328360830312841649161001979945962241028261395674346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11236450318076689314491928310594836573866989820953010537031709681 : Int) * (2239802432489847162961 : Int) * (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 : Int) = (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441 : Int) * 45311189756493698328360830312841649161001979945962241028261395674346481 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP3 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441) (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441 : Int) * 16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 = (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441 : Int) * 16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP3 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 3 q11EdgeS000G023082P05LogP3 q11EdgeS000G023082P05LogP4 q11EdgeS000G023082P05LogP3_exact hBridge19
theorem q11EdgeS000G023082P05LogP5_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P05LogP5 := by
  have hBridge1 : q11EdgeS000G023082P05LogP5 = N3.frac (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801) (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP4 = N3.frac (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441) (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25167428754979485599169526189171261310868909779533983835328146969478666209333248325441 : Int) * (2239802432489847162961 : Int) * (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 : Int) = (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801 : Int) * 16153772207966422415882385632973295583831545278681490979837048000228083699402679227415586731841 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP4 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801) (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801 : Int) * 5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 = (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801 : Int) * 5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP4 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 4 q11EdgeS000G023082P05LogP4 q11EdgeS000G023082P05LogP5 q11EdgeS000G023082P05LogP4_exact hBridge19
theorem q11EdgeS000G023082P05LogP6_exact : (q11EdgeS000G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P05LogP6 := by
  have hBridge1 : q11EdgeS000G023082P05LogP6 = N3.frac (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761) (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361) := rfl
  have hBridge2 : q11EdgeS000G023082P05LogP5 = N3.frac (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801) (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801) := rfl
  have hBridge3 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hInt4 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge8 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge10 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge9.trans hBridge8
  have hInt11 : (5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56370068144917977529778675361301830770043824310271918150300461062713272945249205197638867104139777889190801 : Int) * (2239802432489847162961 : Int) * (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 : Int) = (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761 : Int) * 5758938530398477927094332195128540312808975364499857512124514705892662840301894628119119909877118526953459738170278801 * 356507350497265881876561 := rfl
  have hBridge15 : (q11EdgeS000G023082P05LogP5 * (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761) (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761 : Int) * 2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 = (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761 : Int) * 2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 := rfl
  have hBridge19 : (q11EdgeS000G023082P05LogP5 * (q11EdgeS000G023082P05LogY ^ 2)) = q11EdgeS000G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05LogY ^ 2) 5 q11EdgeS000G023082P05LogP5 q11EdgeS000G023082P05LogP6 q11EdgeS000G023082P05LogP5_exact hBridge19
def q11EdgeS000G023082P05LogPositive : QI := ⟨((936791012925 : Rat) / 1099511627776), ((936791012927 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P05LogPositive_exact : logPos q11EdgeS000G023082P05LogArgument q11EdgeS000G023082P05LogK = q11EdgeS000G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P05LogArgument q11EdgeS000G023082P05LogK q11EdgeS000G023082P05LogDown q11EdgeS000G023082P05LogUp q11EdgeS000G023082P05LogY q11EdgeS000G023082P05LogH0 q11EdgeS000G023082P05LogP6 q11EdgeS000G023082P05LogPositive
    q11EdgeS000G023082P05LogDown_exact q11EdgeS000G023082P05LogUp_exact q11EdgeS000G023082P05LogY_exact q11EdgeS000G023082P05LogH0_exact q11EdgeS000G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05LogDown = N3.frac (322204457975) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G023082P05LogUp = N3.frac (1288817831901) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P05LogY = N3.frac (47326551031) (597082364919) := rfl
  have hBridge7 : q11EdgeS000G023082P05LogH0 = N3.frac (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812) (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385) := rfl
  have hBridge8 : q11EdgeS000G023082P05LogP6 = N3.frac (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761) (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (322204457975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322204457974 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (597082364919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597082364918 rfl
  have hInt15 : (0 : Int) * 597082364919 ≤ (47326551031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47326551031 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47326551031 : Int) * (2221852177741834394997785619263621786892330917262361979572533623782012509147900964079481589921602934685927181263343012812 : Int) * (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) = (105152600473237407838413712242077733139243306058356213041833692111882770234068489303041683405449756577732892701609590145504404809172 : Int) * 597082364919 * 2217191334203414001931317895124488020431455515332445142167938161768675193516229431825861165302690632877081999195557338385 := rfl
  have hBridge21 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0) = N3.frac (105152600473237407838413712242077733139243306058356213041833692111882770234068489303041683405449756577732892701609590145504404809172) (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (105152600473237407838413712242077733139243306058356213041833692111882770234068489303041683405449756577732892701609590145504404809172 : Int) * (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) = (210305200946474815676827424484155466278486612116712426083667384223765540468136978606083366810899513155465785403219180291008809618344 : Int) * 1 * 1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) = N3.frac (210305200946474815676827424484155466278486612116712426083667384223765540468136978606083366810899513155465785403219180291008809618344) (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1225872142275775294121492240226686571929449598109505333641510074392934697716860185082185765935462451888860617564835819155036517796123749581198406625012759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47326551031 : Int) * (126257815750605732468425940998990350264766923887049066178373335935378776902749316500967735046780606130938362529236822897869121761 : Int) * (1225872142275775294121492240226686571929449598109505333641510074392934697716860185082185765935462451888860617564835819155036517796123749581198406625012759 : Int) = (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 597082364919 * 2053103917148979456813398895525195895656691293600167421496569632456247201248049267680645293581220943728491317955511239909811987545166437083361 := rfl
  have hBridge31 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) = N3.frac (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591) (1225872142275775294121492240226686571929449598109505333641510074392934697716860185082185765935462451888860617564835819155036517796123749581198406625012759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (597082364919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47326551031 : Int) * (47326551031 : Int) * (356507350497265881876561 : Int) = (2239802432489847162961 : Int) * 597082364919 * 597082364919 := rfl
  have hBridge36 : (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) = N3.frac (2239802432489847162961) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082P05LogY ^ 2) = (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogY) := pow_two q11EdgeS000G023082P05LogY
  have hBridge38 : (q11EdgeS000G023082P05LogY ^ 2) = N3.frac (2239802432489847162961) (356507350497265881876561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356507350497265881876561 - (2239802432489847162961 : Int) * 1) * (356507350497265881876561 : Int) = (354267548064776034713600 : Int) * 1 * 356507350497265881876561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2)) = N3.frac (354267548064776034713600) (356507350497265881876561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1225872142275775294121492240226686571929449598109505333641510074392934697716860185082185765935462451888860617564835819155036517796123749581198406625012759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356507350497265881876561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1218170445796415105284569534102765626531990907429109461317273061450858004524775931294087358043383004082390293664240208570445221438874140743450847766118400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (354267548064776034713600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 356507350497265881876561 * (1218170445796415105284569534102765626531990907429109461317273061450858004524775931294087358043383004082390293664240208570445221438874140743450847766118400 : Int) = (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 1225872142275775294121492240226686571929449598109505333641510074392934697716860185082185765935462451888860617564835819155036517796123749581198406625012759 * (354267548064776034713600 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))) = N3.frac (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591) (1218170445796415105284569534102765626531990907429109461317273061450858004524775931294087358043383004082390293664240208570445221438874140743450847766118400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1218170445796415105284569534102765626531990907429109461317273061450858004524775931294087358043383004082390293664240208570445221438874140743450847766118400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * (609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 : Int) = (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 1 * 1218170445796415105284569534102765626531990907429109461317273061450858004524775931294087358043383004082390293664240208570445221438874140743450847766118400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2)))) = N3.frac (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591) (609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G023082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G023082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G023082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1288817831901 : Int) * 274877906944 - (322204457975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288817831900 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (322204457975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1288817831900 : Int) = (1 : Int) * 1099511627776 * (322204457975 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) / q11EdgeS000G023082P05LogDown) = N3.frac (1) (1288817831900) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((210305200946474815676827424484155466278486612116712426083667384223765540468136978606083366810899513155465785403219180291008809618344 : Int) * 609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 - (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815) * (15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800 : Int) = (2483476929485768272446058230863559966149357198002071893929164010881277844400199477094283299025256922511878070085187927779745716232281028728276168321679111 : Int) * 1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 * 609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) = N3.frac (2483476929485768272446058230863559966149357198002071893929164010881277844400199477094283299025256922511878070085187927779745716232281028728276168321679111) (15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2483476929485768272446058230863559966149357198002071893929164010881277844400199477094283299025256922511878070085187927779745716232281028728276168321679111 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800) * (298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000 : Int) = (254050763901703656904231588939700886639301001291439205523177369974228285440295373873263988094879015688689754336768107756926848866883463676130428788303775394321581734827 : Int) * 15633187387720660517818642354318825540493883312006904753571670955286011058067957784940787761556748552390675435357749343320713675132218139540952546331852800 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogK : Rat) * L2.lo)) = N3.frac (254050763901703656904231588939700886639301001291439205523177369974228285440295373873263988094879015688689754336768107756926848866883463676130428788303775394321581734827) (298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((210305200946474815676827424484155466278486612116712426083667384223765540468136978606083366810899513155465785403219180291008809618344 : Int) * 609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 + (5975346960183637766828093892932911931282056184661320510491681831715409803402329651583419873575949528316965882155504728360312292181119085591 : Int) * 1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815) * (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) = (7450430788458225020770042972806771424907583262443633118439929876002449252202682604392573855842114614196164906482924596085089096425010574277824397304218347 : Int) * 1323845845304087325276789322231314527148298249832042209976465688286990176358240244362376868762691709552076933115567831161180936115815 * 609085222898207552642284767051382813265995453714554730658636530725429002262387965647043679021691502041195146832120104285222610719437070371725423883059200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) = N3.frac (7450430788458225020770042972806771424907583262443633118439929876002449252202682604392573855842114614196164906482924596085089096425010574277824397304218347) (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288817831900 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7450430788458225020770042972806771424907583262443633118439929876002449252202682604392573855842114614196164906482924596085089096425010574277824397304218347 : Int) * 1288817831900 + (1 : Int) * 46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400) * (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) = (7450430788494614618277412766324799740343522472947259647240458892224788356592178624038858106911858339150805833698646203999376093054174873960103377741890283 : Int) * 46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 * 1288817831900 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) / q11EdgeS000G023082P05LogDown)) = N3.frac (7450430788494614618277412766324799740343522472947259647240458892224788356592178624038858106911858339150805833698646203999376093054174873960103377741890283) (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7450430788494614618277412766324799740343522472947259647240458892224788356592178624038858106911858339150805833698646203999376093054174873960103377741890283 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400) * (894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000 : Int) = (762152291705822598691708927660038973994305797873112180665495559582356173185897245384247115709241299785376094117019576458290292592612919940081750647943735935212037868799 : Int) * 46899562163161981553455927062956476621481649936020714260715012865858033174203873354822363284670245657172026306073248029962141025396654418622857638995558400 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) / q11EdgeS000G023082P05LogDown)) + ((q11EdgeS000G023082P05LogK : Rat) * L2.hi)) = N3.frac (762152291705822598691708927660038973994305797873112180665495559582356173185897245384247115709241299785376094117019576458290292592612919940081750647943735935212037868799) (894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936791012925 : Int) * 298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000 ≤ (254050763901703656904231588939700886639301001291439205523177369974228285440295373873263988094879015688689754336768107756926848866883463676130428788303775394321581734827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274258266275285028582941395317491785790065927487062352457721067672361628053189429513808122300485313035122656104547387982349145353661276903336404976818600466664759754752 rfl
  have hInt114 : (254050763901703656904231588939700886639301001291439205523177369974228285440295373873263988094879015688689754336768107756926848866883463676130428788303775394321581734827 : Int) * 1099511627776 < ((936791012925 : Int)+1) * 298179385904706201893208357893349180993917146911752791472848338227958890115126758288207774382719965980351933200030314318098329069752085486239481856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23921119629421173310266962575857395203851219424690439015127270555597262061937328774399652082234652945229277095482926335749183716090808582903076879181399533335240245247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogK : Rat) * L2.lo))) = N3.frac (936791012925) 1099511627776 := root129_rdn_cert (936791012925 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936791012927 : Int)-1) * 894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000 < (762152291705822598691708927660038973994305797873112180665495559582356173185897245384247115709241299785376094117019576458290292592612919940081750647943735935212037868799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 710679878688541634041762818367645874637461692699067089260061015719070164417268366291988287770424333705111765440364588479764425341971713945444393419693432833342412161023 rfl
  have hInt118 : (762152291705822598691708927660038973994305797873112180665495559582356173185897245384247115709241299785376094117019576458290292592612919940081750647943735935212037868799 : Int) * 1099511627776 ≤ (936791012927 : Int) * 894538157714118605679625073680047542981751440735258374418545014683876670345380274864623323148159897941055799600090942954294987209256256458718445568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183858279025576971637862255312401668344289748036191285158483998964806505928111908572635035377735564235944034159726354474530561867284542513274052148306567166657587838976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) / q11EdgeS000G023082P05LogDown)) + ((q11EdgeS000G023082P05LogK : Rat) * L2.hi))) = N3.frac (936791012927) 1099511627776 := root129_rup_cert (936791012927 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082P05LogPositive.lo = N3.frac (936791012925) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G023082P05LogPositive.hi = N3.frac (936791012927) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936791012925 : Int) * 1099511627776 = (936791012925 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogK : Rat) * L2.lo))) = q11EdgeS000G023082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936791012927 : Int) * 1099511627776 = (936791012927 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P05LogY * q11EdgeS000G023082P05LogP6) / ((1 : Rat) - (q11EdgeS000G023082P05LogY ^ 2))))) + ((q11EdgeS000G023082P05LogUp - q11EdgeS000G023082P05LogDown) / q11EdgeS000G023082P05LogDown)) + ((q11EdgeS000G023082P05LogK : Rat) * L2.hi))) = q11EdgeS000G023082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082P05LogValue : QI := ⟨((936791012925 : Rat) / 1099511627776), ((936791012927 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G023082P05LogValue_exact : logI q11EdgeS000G023082P05LogArgument = q11EdgeS000G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P05LogArgument q11EdgeS000G023082P05LogK q11EdgeS000G023082P05LogPositive q11EdgeS000G023082P05LogValue q11EdgeS000G023082P05LogK_exact q11EdgeS000G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05LogArgument = N3.frac (916355387909643048242181630099055747976809) (390878904389353386098479295323071006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390878904389353386098479295323071006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390878904389353386098479295323071006249999 rfl
  have hInt7 : (0 : Int) * 390878904389353386098479295323071006250000 < (916355387909643048242181630099055747976809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916355387909643048242181630099055747976808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P05LogPositive.lo = N3.frac (936791012925) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G023082P05LogPositive.hi = N3.frac (936791012927) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G023082P05LogValue.lo = N3.frac (936791012925) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G023082P05LogValue.hi = N3.frac (936791012927) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936791012925 : Int) * 1099511627776 = (936791012925 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G023082P05LogPositive.lo = q11EdgeS000G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936791012927 : Int) * 1099511627776 = (936791012927 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G023082P05LogPositive.hi = q11EdgeS000G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P05AtanMagnitude : Rat := ((956916791604148179053 : Rat) / 25800035962500000000)
def q11EdgeS000G023082P05AtanReduced : Rat := ((25800035962500000000 : Rat) / 956916791604148179053)
def q11EdgeS000G023082P05AtanRatio : Rat := ((25800035962500000000 : Rat) / 956916791604148179053)
def q11EdgeS000G023082P05AtanDown : Rat := ((14822312549 : Rat) / 549755813888)
def q11EdgeS000G023082P05AtanUp : Rat := ((29644625099 : Rat) / 1099511627776)
def q11EdgeS000G023082P05AtanIndex : Nat := 0
theorem q11EdgeS000G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P05AtanArgument = q11EdgeS000G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P05AtanArgument = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt5 : (0 : Int) * 25800035962500000000 ≤ (956916791604148179053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956916791604148179053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P05AtanMagnitude = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hInt8 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956916791604148179053 : Int) * 25800035962500000000 = (956916791604148179053 : Int) * 25800035962500000000 := rfl
  have hBridge11 : q11EdgeS000G023082P05AtanArgument = q11EdgeS000G023082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P05AtanMagnitude = q11EdgeS000G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P05AtanMagnitude = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt5 : (1 : Int) * 25800035962500000000 < (956916791604148179053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931116755641648179052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25800035962500000000 * (956916791604148179053 : Int) = (25800035962500000000 : Int) * 1 * (956916791604148179053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P05AtanMagnitude) = N3.frac (25800035962500000000) (956916791604148179053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P05AtanReduced = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hInt14 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25800035962500000000 : Int) * 956916791604148179053 = (25800035962500000000 : Int) * 956916791604148179053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P05AtanMagnitude) = q11EdgeS000G023082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P05AtanIndex_exact : atIdx q11EdgeS000G023082P05AtanReduced = q11EdgeS000G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P05AtanReduced = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956916791604148179053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956916791604148179052 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25800035962500000000 : Int) * 8 < (1 : Int) * 956916791604148179053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750516503904148179052 rfl
  have hBridge13 : q11EdgeS000G023082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P05AtanIndex]
theorem q11EdgeS000G023082P05AtanRatio_exact : (q11EdgeS000G023082P05AtanReduced - (q11EdgeS000G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P05AtanReduced * ((q11EdgeS000G023082P05AtanIndex : Rat) / 4)) = q11EdgeS000G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P05AtanReduced = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25800035962500000000 : Int) * 1 - (0 : Int) * 956916791604148179053) * (956916791604148179053 : Int) = (25800035962500000000 : Int) * 956916791604148179053 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P05AtanReduced - ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (25800035962500000000) (956916791604148179053) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25800035962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956916791604148179053 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P05AtanReduced * ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P05AtanReduced * ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25800035962500000000 : Int) * 1 * (956916791604148179053 : Int) = (25800035962500000000 : Int) * 956916791604148179053 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P05AtanReduced - ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P05AtanReduced * ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25800035962500000000) (956916791604148179053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P05AtanRatio = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hInt35 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956916791604148179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25800035962500000000 : Int) * 956916791604148179053 = (25800035962500000000 : Int) * 956916791604148179053 := rfl
  have hBridge38 : ((q11EdgeS000G023082P05AtanReduced - ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P05AtanReduced * ((q11EdgeS000G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P05AtanDown_exact : rdn q11EdgeS000G023082P05AtanRatio = q11EdgeS000G023082P05AtanDown := by
  have hBridge1 : q11EdgeS000G023082P05AtanRatio = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hInt2 : 0 < (956916791604148179053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29644625098 : Int) * 956916791604148179053 ≤ (25800035962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721747104734438327806 rfl
  have hInt4 : (25800035962500000000 : Int) * 1099511627776 < ((29644625098 : Int)+1) * 956916791604148179053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235169686869709851246 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P05AtanRatio) = N3.frac (29644625098) 1099511627776 := root129_rdn_cert (29644625098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29644625098 : Int) * 549755813888 = (14822312549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P05AtanRatio) = q11EdgeS000G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P05AtanUp_exact : rup q11EdgeS000G023082P05AtanRatio = q11EdgeS000G023082P05AtanUp := by
  have hBridge1 : q11EdgeS000G023082P05AtanRatio = N3.frac (25800035962500000000) (956916791604148179053) := rfl
  have hInt2 : 0 < (956916791604148179053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29644625099 : Int)-1) * 956916791604148179053 < (25800035962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721747104734438327805 rfl
  have hInt4 : (25800035962500000000 : Int) * 1099511627776 ≤ (29644625099 : Int) * 956916791604148179053 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235169686869709851247 rfl
  have hBridge5 : (rup q11EdgeS000G023082P05AtanRatio) = N3.frac (29644625099) 1099511627776 := root129_rup_cert (29644625099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P05AtanUp = N3.frac (29644625099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29644625099 : Int) * 1099511627776 = (29644625099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P05AtanRatio) = q11EdgeS000G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P05AtanH0 : Rat := ((794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927 : Rat) / (315 * 2 ^ 390))
def q11EdgeS000G023082P05AtanH1 : Rat := ((875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433 : Rat) / (315 * 2 ^ 312))
def q11EdgeS000G023082P05AtanH2 : Rat := ((1738337514778518173230163468618075584331631378943272305576028648958951847 : Rat) / (315 * 2 ^ 234))
def q11EdgeS000G023082P05AtanH3 : Rat := ((821630143682682236298925398938659872006430601549 : Rat) / (63 * 2 ^ 156))
def q11EdgeS000G023082P05AtanH4 : Rat := ((302051699581502549504125 : Rat) / (9 * 2 ^ 78))
def q11EdgeS000G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P05AtanP1 : Rat := ((219700949300242877401 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G023082P05AtanP2 : Rat := ((48268507123427891281126492528031916514801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G023082P05AtanP3 : Rat := ((10604636836322643314120971734233239481857581512117463844912201 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G023082P05AtanP4 : Rat := ((2329848779924409083831030491055093749992755817547500415885447274477773042452069601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G023082P05AtanP5 : Rat := ((511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G023082P05AtanP6 : Rat := ((112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G023082P05AtanH6_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 6 0 = q11EdgeS000G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P05AtanH5_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 5 1 = q11EdgeS000G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-219700949300242877401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH6)) = q11EdgeS000G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 5 0 q11EdgeS000G023082P05AtanH6 q11EdgeS000G023082P05AtanH5 q11EdgeS000G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29af00c043270b02 : q11EdgeS000G023082P05AtanH4 = N3.frac (302051699581502549504125) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanH4_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 4 2 = q11EdgeS000G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH4 = N3.frac (302051699581502549504125) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29af00c043270b02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-219700949300242877401 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-19972813572749352491 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH5) = N3.frac (-19972813572749352491) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-19972813572749352491 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302051699581502549504125 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH5)) = N3.frac (302051699581502549504125) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302051699581502549504125 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302051699581502549504125 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH5)) = q11EdgeS000G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 4 1 q11EdgeS000G023082P05AtanH5 q11EdgeS000G023082P05AtanH4 q11EdgeS000G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba798bc8b5152ce5 : q11EdgeS000G023082P05AtanH3 = N3.frac (821630143682682236298925398938659872006430601549) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanH3_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 3 3 = q11EdgeS000G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH3 = N3.frac (821630143682682236298925398938659872006430601549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba798bc8b5152ce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH4 = N3.frac (302051699581502549504125) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_29af00c043270b02
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-219700949300242877401 : Int) * (302051699581502549504125 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-66361045135807884378188494892760935718779125 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH4) = N3.frac (-66361045135807884378188494892760935718779125) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-66361045135807884378188494892760935718779125 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821630143682682236298925398938659872006430601549 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH4)) = N3.frac (821630143682682236298925398938659872006430601549) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821630143682682236298925398938659872006430601549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821630143682682236298925398938659872006430601549 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH4)) = q11EdgeS000G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 3 2 q11EdgeS000G023082P05AtanH4 q11EdgeS000G023082P05AtanH3 q11EdgeS000G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c68999fc6985de3 : q11EdgeS000G023082P05AtanH2 = N3.frac (1738337514778518173230163468618075584331631378943272305576028648958951847) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanH2_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 2 4 = q11EdgeS000G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH2 = N3.frac (1738337514778518173230163468618075584331631378943272305576028648958951847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c68999fc6985de3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH3 = N3.frac (821630143682682236298925398938659872006430601549) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba798bc8b5152ce5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-219700949300242877401 : Int) * (821630143682682236298925398938659872006430601549 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-180512922540780240679001735146965937209616408733021264985491087694149 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH3) = N3.frac (-180512922540780240679001735146965937209616408733021264985491087694149) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-180512922540780240679001735146965937209616408733021264985491087694149 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738337514778518173230163468618075584331631378943272305576028648958951847 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH3)) = N3.frac (1738337514778518173230163468618075584331631378943272305576028648958951847) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738337514778518173230163468618075584331631378943272305576028648958951847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738337514778518173230163468618075584331631378943272305576028648958951847 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH3)) = q11EdgeS000G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 2 3 q11EdgeS000G023082P05AtanH3 q11EdgeS000G023082P05AtanH2 q11EdgeS000G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea76ed7b3218a256 : q11EdgeS000G023082P05AtanH1 = N3.frac (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanH1_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 1 5 = q11EdgeS000G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH1 = N3.frac (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea76ed7b3218a256
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH2 = N3.frac (1738337514778518173230163468618075584331631378943272305576028648958951847) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c68999fc6985de3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-219700949300242877401 : Int) * (1738337514778518173230163468618075584331631378943272305576028648958951847 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-381914402201065424803618967034117374894874723231048979334860965604291761165049048680283509647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH2) = N3.frac (-381914402201065424803618967034117374894874723231048979334860965604291761165049048680283509647) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-381914402201065424803618967034117374894874723231048979334860965604291761165049048680283509647 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH2)) = N3.frac (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH2)) = q11EdgeS000G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 1 4 q11EdgeS000G023082P05AtanH2 q11EdgeS000G023082P05AtanH1 q11EdgeS000G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c453a50697ccf183 : q11EdgeS000G023082P05AtanH0 = N3.frac (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanH0_exact : hsum (-q11EdgeS000G023082P05AtanDown ^ 2) 0 6 = q11EdgeS000G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge8 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (-219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P05AtanH0 = N3.frac (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c453a50697ccf183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P05AtanH1 = N3.frac (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ea76ed7b3218a256
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-219700949300242877401 : Int) * (875706518299734710557529502704071242130120652024614813694256423492728017641050801546675259960433 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-192393553378862227170853362512331068897415248668750246943250940032951327331211476872655003441720033806377089329874633 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH1) = N3.frac (-192393553378862227170853362512331068897415248668750246943250940032951327331211476872655003441720033806377089329874633) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-192393553378862227170853362512331068897415248668750246943250940032951327331211476872655003441720033806377089329874633 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH1)) = N3.frac (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P05AtanDown ^ 2)) * q11EdgeS000G023082P05AtanH1)) = q11EdgeS000G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P05AtanDown ^ 2) 0 5 q11EdgeS000G023082P05AtanH1 q11EdgeS000G023082P05AtanH0 q11EdgeS000G023082P05AtanH1_exact hBridge33
theorem q11EdgeS000G023082P05AtanP0_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_425d47745c7dc0d4 : q11EdgeS000G023082P05AtanP1 = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP1_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP1 = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_425d47745c7dc0d4
  have hBridge2 : q11EdgeS000G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP0 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219700949300242877401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (219700949300242877401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP0 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 0 q11EdgeS000G023082P05AtanP0 q11EdgeS000G023082P05AtanP1 q11EdgeS000G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_10430f3ed7282102 : q11EdgeS000G023082P05AtanP2 = N3.frac (48268507123427891281126492528031916514801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP2_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP2 = N3.frac (48268507123427891281126492528031916514801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10430f3ed7282102
  have hBridge2 : q11EdgeS000G023082P05AtanP1 = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_425d47745c7dc0d4
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219700949300242877401 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (48268507123427891281126492528031916514801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP1 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (48268507123427891281126492528031916514801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48268507123427891281126492528031916514801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (48268507123427891281126492528031916514801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP1 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 1 q11EdgeS000G023082P05AtanP1 q11EdgeS000G023082P05AtanP2 q11EdgeS000G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_91fd1d2616e20bf2 : q11EdgeS000G023082P05AtanP3 = N3.frac (10604636836322643314120971734233239481857581512117463844912201) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP3_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP3 = N3.frac (10604636836322643314120971734233239481857581512117463844912201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91fd1d2616e20bf2
  have hBridge2 : q11EdgeS000G023082P05AtanP2 = N3.frac (48268507123427891281126492528031916514801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10430f3ed7282102
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48268507123427891281126492528031916514801 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10604636836322643314120971734233239481857581512117463844912201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP2 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (10604636836322643314120971734233239481857581512117463844912201) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10604636836322643314120971734233239481857581512117463844912201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10604636836322643314120971734233239481857581512117463844912201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP2 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 2 q11EdgeS000G023082P05AtanP2 q11EdgeS000G023082P05AtanP3 q11EdgeS000G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec1a56b67645ebb5 : q11EdgeS000G023082P05AtanP4 = N3.frac (2329848779924409083831030491055093749992755817547500415885447274477773042452069601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP4_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP4 = N3.frac (2329848779924409083831030491055093749992755817547500415885447274477773042452069601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec1a56b67645ebb5
  have hBridge2 : q11EdgeS000G023082P05AtanP3 = N3.frac (10604636836322643314120971734233239481857581512117463844912201) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91fd1d2616e20bf2
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10604636836322643314120971734233239481857581512117463844912201 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2329848779924409083831030491055093749992755817547500415885447274477773042452069601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP3 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (2329848779924409083831030491055093749992755817547500415885447274477773042452069601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2329848779924409083831030491055093749992755817547500415885447274477773042452069601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2329848779924409083831030491055093749992755817547500415885447274477773042452069601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP3 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 3 q11EdgeS000G023082P05AtanP3 q11EdgeS000G023082P05AtanP4 q11EdgeS000G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb447aec800d679c : q11EdgeS000G023082P05AtanP5 = N3.frac (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP5_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP5 = N3.frac (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb447aec800d679c
  have hBridge2 : q11EdgeS000G023082P05AtanP4 = N3.frac (2329848779924409083831030491055093749992755817547500415885447274477773042452069601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec1a56b67645ebb5
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2329848779924409083831030491055093749992755817547500415885447274477773042452069601 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP4 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP4 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 4 q11EdgeS000G023082P05AtanP4 q11EdgeS000G023082P05AtanP5 q11EdgeS000G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b6a5a26c4c71e95 : q11EdgeS000G023082P05AtanP6 = N3.frac (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanP6_exact : (q11EdgeS000G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P05AtanP6 = N3.frac (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b6a5a26c4c71e95
  have hBridge2 : q11EdgeS000G023082P05AtanP5 = N3.frac (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb447aec800d679c
  have hBridge3 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14822312549 : Int) * (14822312549 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (219700949300242877401 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P05AtanDown ^ 2) = (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanDown) := pow_two q11EdgeS000G023082P05AtanDown
  have hBridge10 : (q11EdgeS000G023082P05AtanDown ^ 2) = N3.frac (219700949300242877401) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (511869988675405325575611741136790927282724536156093023513971133352921075724416586238190850631761987001 : Int) * (219700949300242877401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P05AtanP5 * (q11EdgeS000G023082P05AtanDown ^ 2)) = N3.frac (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P05AtanP5 * (q11EdgeS000G023082P05AtanDown ^ 2)) = q11EdgeS000G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P05AtanDown ^ 2) 5 q11EdgeS000G023082P05AtanP5 q11EdgeS000G023082P05AtanP6 q11EdgeS000G023082P05AtanP5_exact hBridge19
def q11EdgeS000G023082P05AtanSeries : QI := ⟨((46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Rat) / (4095 * 2 ^ 507)), ((46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G023082P05AtanShifted : QI := ⟨((46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Rat) / (4095 * 2 ^ 507)), ((46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS000G023082P05AtanPositive : QI := ⟨((50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Rat) / (78105926513671875 * 2 ^ 507)), ((50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS000G023082P05AtanValue : QI := ⟨((424367845283 : Rat) / 274877906944), ((848735690567 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_48ad86ed60ab7d4e : q11EdgeS000G023082P05AtanSeries.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e3dabb0606deedb : q11EdgeS000G023082P05AtanSeries.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanSeries_exact : atser q11EdgeS000G023082P05AtanRatio = q11EdgeS000G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P05AtanRatio q11EdgeS000G023082P05AtanDown q11EdgeS000G023082P05AtanUp q11EdgeS000G023082P05AtanH0 q11EdgeS000G023082P05AtanP6 q11EdgeS000G023082P05AtanSeries
    q11EdgeS000G023082P05AtanDown_exact q11EdgeS000G023082P05AtanUp_exact q11EdgeS000G023082P05AtanH0_exact q11EdgeS000G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05AtanDown = N3.frac (14822312549) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G023082P05AtanUp = N3.frac (29644625099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P05AtanH0 = N3.frac (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c453a50697ccf183
  have hBridge7 : q11EdgeS000G023082P05AtanP6 = N3.frac (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b6a5a26c4c71e95
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14822312549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14822312549 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (14822312549 : Int) * (794152051365933838692374595056382923241510128443914654578894344089560799586052554449238952695038179284855243195255535927 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (11771169916775373728353725710913017965711939334544838027249745946943821019602820783186460312031281774848021716861482987432492447923 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) = N3.frac (11771169916775373728353725710913017965711939334544838027249745946943821019602820783186460312031281774848021716861482987432492447923) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14822312549 : Int) * (112458322430291121243736850334076191288314238649794618372667202214298957460689291071825916291079437436517381608753398664401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) = N3.frac (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat)) = N3.frac (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((11771169916775373728353725710913017965711939334544838027249745946943821019602820783186460312031281774848021716861482987432492447923 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) - ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat))) = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((11771169916775373728353725710913017965711939334544838027249745946943821019602820783186460312031281774848021716861482987432492447923 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1666892403797992264134321204360512372454904616594231588177851029981724024407192053243838939384690282271151976276047309269750781868149 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (46249031528247388668803579834070100056995969541838397789120829408725366653778374054433747915328505801528958617734041343370752122878939108739379196934502391 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) + ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat))) = N3.frac (46249031528247388668803579834070100056995969541838397789120829408725366653778374054433747915328505801528958617734041343370752122878939108739379196934502391) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29644625099 : Int) * 549755813888 - (14822312549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G023082P05AtanUp - q11EdgeS000G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((46249031528247388668803579834070100056995969541838397789120829408725366653778374054433747915328505801528958617734041343370752122878939108739379196934502391 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) + ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P05AtanUp - q11EdgeS000G023082P05AtanDown)) = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P05AtanSeries.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48ad86ed60ab7d4e
  have hBridge52 : q11EdgeS000G023082P05AtanSeries.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e3dabb0606deedb
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) - ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat))) = q11EdgeS000G023082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanH0) + ((q11EdgeS000G023082P05AtanDown * q11EdgeS000G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P05AtanUp - q11EdgeS000G023082P05AtanDown)) = q11EdgeS000G023082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7514789a5c814741 : q11EdgeS000G023082P05AtanShifted.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29a6ebd3cf41af03 : q11EdgeS000G023082P05AtanShifted.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanShifted_exact : atanS q11EdgeS000G023082P05AtanReduced = q11EdgeS000G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P05AtanReduced q11EdgeS000G023082P05AtanRatio q11EdgeS000G023082P05AtanIndex q11EdgeS000G023082P05AtanSeries q11EdgeS000G023082P05AtanShifted
    q11EdgeS000G023082P05AtanIndex_exact q11EdgeS000G023082P05AtanRatio_exact q11EdgeS000G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05AtanSeries.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48ad86ed60ab7d4e
  have hBridge5 : q11EdgeS000G023082P05AtanSeries.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e3dabb0606deedb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P05AtanSeries.lo) = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P05AtanSeries.hi) = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P05AtanShifted.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7514789a5c814741
  have hBridge17 : q11EdgeS000G023082P05AtanShifted.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29a6ebd3cf41af03
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P05AtanSeries.lo) = q11EdgeS000G023082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P05AtanSeries.hi) = q11EdgeS000G023082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d466a8ef062682e1 : q11EdgeS000G023082P05AtanPositive.lo = N3.frac (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f08b59af4739491 : q11EdgeS000G023082P05AtanPositive.hi = N3.frac (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P05AtanPositive_exact : atanP q11EdgeS000G023082P05AtanMagnitude = q11EdgeS000G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P05AtanMagnitude q11EdgeS000G023082P05AtanReduced q11EdgeS000G023082P05AtanShifted q11EdgeS000G023082P05AtanPositive
    q11EdgeS000G023082P05AtanReduced_exact q11EdgeS000G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05AtanMagnitude = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt7 : (1 : Int) * 25800035962500000000 < (956916791604148179053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931116755641648179052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P05AtanShifted.lo = N3.frac (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7514789a5c814741
  have hBridge24 : q11EdgeS000G023082P05AtanShifted.hi = N3.frac (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29a6ebd3cf41af03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (46249031529807881871140492454615466348011962708591389658531602951543756271657511904832544328218234011007107985641694087870527528244766679589804676466882551 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P05AtanShifted.hi) = N3.frac (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (46249031528247388667753437619677364930591347183091274994474239500271000753226327905545261779951974807985340085921686465539926377825029303899436204357568521 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P05AtanShifted.lo) = N3.frac (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P05AtanPositive.lo = N3.frac (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d466a8ef062682e1
  have hBridge46 : q11EdgeS000G023082P05AtanPositive.hi = N3.frac (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f08b59af4739491
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P05AtanShifted.hi) = q11EdgeS000G023082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P05AtanShifted.lo) = q11EdgeS000G023082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P05AtanValue_exact : atanI q11EdgeS000G023082P05AtanArgument = q11EdgeS000G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P05AtanArgument q11EdgeS000G023082P05AtanMagnitude q11EdgeS000G023082P05AtanPositive q11EdgeS000G023082P05AtanValue
    q11EdgeS000G023082P05AtanMagnitude_exact q11EdgeS000G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05AtanArgument = N3.frac (956916791604148179053) (25800035962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt7 : (0 : Int) * 25800035962500000000 ≤ (956916791604148179053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956916791604148179053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P05AtanPositive.lo = N3.frac (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d466a8ef062682e1
  have hBridge10 : q11EdgeS000G023082P05AtanPositive.hi = N3.frac (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f08b59af4739491
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1697471381132 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8096558577145846371010646012138370954242286896462927939726694785668637115596540042230266285019695799586738366323595185087698788235945278920564284703751431109205752283136 rfl
  have hInt13 : (50523615864149526023488225809733546681909634697720546215842010750638734017056873467854339643730606141145650949365777667441832096754879775733262801935874627620802267693861 : Int) * 1099511627776 < ((1697471381132 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24629355825526763389008914067229350062181417152722497628960019453476059896798826906614926654615503232475959318008334724049861430405169673602336888339448568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P05AtanPositive.lo) = N3.frac (1697471381132) 1099511627776 := root129_rdn_cert (1697471381132 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1697471381134 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8096558779081541899695197980481092985479900965047141482831346525823982306269120550487663360767605774315575910695295642948599666069799608104158279126091564562749170122751 rfl
  have hInt17 : (50523615864179290069431790357083711286675549292045533370272147220013246111911399873509125372221123381220950062786030224002189094667882682719333912815100748915094019652827 : Int) * 1099511627776 ≤ (1697471381134 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24629355623591067860324362098886628030943803084138284085855367713320714706126246398357529578867593257747121773636634266188960552571315344418742893917108435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS000G023082P05AtanPositive.hi) = N3.frac (1697471381134) 1099511627776 := root129_rup_cert (1697471381134 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P05AtanValue.lo = N3.frac (424367845283) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G023082P05AtanValue.hi = N3.frac (848735690567) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697471381132 : Int) * 274877906944 = (424367845283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P05AtanPositive.lo) = q11EdgeS000G023082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697471381134 : Int) * 549755813888 = (848735690567 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P05AtanPositive.hi) = q11EdgeS000G023082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P05 : EV := ⟨⟨((-895918142051 : Rat) / 1099511627776), ((-895918142049 : Rat) / 1099511627776)⟩, ⟨((936791012925 : Rat) / 2199023255552), ((936791012927 : Rat) / 2199023255552)⟩, ⟨((424367845283 : Rat) / 274877906944), ((848735690567 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G023082P05AtU_exact : edge q11EdgeS000G023082P05U q11EdgeS000G023082Y = q11EdgeS000G023082P05 := by
  refine q11Edge082_exact q11EdgeS000G023082P05U q11EdgeS000G023082Y q11EdgeS000G023082P05LogArgument q11EdgeS000G023082P05AtanArgument q11EdgeS000G023082P05LogValue q11EdgeS000G023082P05AtanValue q11EdgeS000G023082P05
    q11EdgeS000G023082P05LogArgument_exact q11EdgeS000G023082P05AtanArgument_exact q11EdgeS000G023082P05LogValue_exact q11EdgeS000G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P05U = N3.frac (956916791604148179053) (625203090514876922500) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (625203090514876922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625203090514876922499 rfl
  have hInt18 : (0 : Int) * 625203090514876922500 ≤ (956916791604148179053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956916791604148179053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P05LogValue.lo = N3.frac (936791012925) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G023082P05LogValue.hi = N3.frac (936791012927) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936791012925 : Int) * (2199023255552 : Int) = (936791012925 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) = N3.frac (936791012925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936791012927 : Int) * (2199023255552 : Int) = (936791012927 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) = N3.frac (936791012927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P05AtanValue.lo = N3.frac (424367845283) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G023082P05AtanValue.hi = N3.frac (848735690567) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936791012925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262232242627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262232242627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956916791604148179053 : Int) * (-1262232242627 : Int) * (1374836135485196382004544798720000 : Int) = (-1207851227873937560882086535092231 : Int) * 625203090514876922500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207851227873937560882086535092231) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (424367845283 : Int) * (1074090730847809673441050624 : Int) = (68429410435187724936796875 : Int) * 250081236205950769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.lo) = N3.frac (68429410435187724936796875) (1074090730847809673441050624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074090730847809673441050624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374836135485196382004544798720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207851227873937560882086535092231 : Int) * 1074090730847809673441050624 + (68429410435187724936796875 : Int) * 1374836135485196382004544798720000) * (1374836135485196382004544798720000 : Int) = (-1120261582516897272962986535092231 : Int) * 1374836135485196382004544798720000 * 1074090730847809673441050624 := rfl
  have hBridge57 : ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.lo)) = N3.frac (-1120261582516897272962986535092231) (1374836135485196382004544798720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936791012927 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262232242625 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262232242625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10998689083881571056036358389760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956916791604148179053 : Int) * (-1262232242625 : Int) * (10998689083881571056036358389760 : Int) = (-9662809822976189818391025909873 : Int) * 625203090514876922500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9662809822976189818391025909873) (10998689083881571056036358389760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (848735690567 : Int) * (2148181461695619346882101248 : Int) = (136858820870536700098359375 : Int) * 250081236205950769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.hi) = N3.frac (136858820870536700098359375) (2148181461695619346882101248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10998689083881571056036358389760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148181461695619346882101248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10998689083881571056036358389760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9662809822976189818391025909873 : Int) * 2148181461695619346882101248 + (136858820870536700098359375 : Int) * 10998689083881571056036358389760) * (10998689083881571056036358389760 : Int) = (-8962092660119041913887425909873 : Int) * 10998689083881571056036358389760 * 2148181461695619346882101248 := rfl
  have hBridge77 : ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.hi)) = N3.frac (-8962092660119041913887425909873) (10998689083881571056036358389760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374836135485196382004544798720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-895918142051 : Int) * 1374836135485196382004544798720000 ≤ (-1120261582516897272962986535092231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402590359870307309589109873311744 rfl
  have hInt80 : (-1120261582516897272962986535092231 : Int) * 1099511627776 < ((-895918142051 : Int)+1) * 1374836135485196382004544798720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972245775614889072415434925408255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.lo))) = N3.frac (-895918142051) 1099511627776 := root129_rdn_cert (-895918142051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10998689083881571056036358389760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-895918142049 : Int)-1) * 10998689083881571056036358389760 < (-8962092660119041913887425909873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9964050087216563618648845975551 rfl
  have hInt84 : (-8962092660119041913887425909873 : Int) * 1099511627776 ≤ (-895918142049 : Int) * 10998689083881571056036358389760 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034638996665007437387512414208 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.hi))) = N3.frac (-895918142049) 1099511627776 := root129_rup_cert (-895918142049 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P05.g.lo = N3.frac (-895918142051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-895918142051 : Int) * 1099511627776 = (-895918142051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.lo))) = q11EdgeS000G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P05.g.hi = N3.frac (-895918142049) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-895918142049 : Int) * 1099511627776 = (-895918142049 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P05AtanValue.hi))) = q11EdgeS000G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P05.l.lo = N3.frac (936791012925) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936791012925 : Int) * 2199023255552 = (936791012925 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.lo) = q11EdgeS000G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P05.l.hi = N3.frac (936791012927) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936791012927 : Int) * 2199023255552 = (936791012927 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P05LogValue.hi) = q11EdgeS000G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P05.a.lo = N3.frac (424367845283) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424367845283 : Int) * 274877906944 = (424367845283 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G023082P05AtanValue.lo = q11EdgeS000G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P05.a.hi = N3.frac (848735690567) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848735690567 : Int) * 549755813888 = (848735690567 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G023082P05AtanValue.hi = q11EdgeS000G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P05_exact : edge (q11EdgeS000G023082X - pinnedEdge 5) q11EdgeS000G023082Y = q11EdgeS000G023082P05 := by
  rw [q11EdgeS000G023082P05U_exact]
  exact q11EdgeS000G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
